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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtPack
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdrBlocks

/-!
# SPQR v1.6.0 `States::recv` `noHeaderReceived` Arm (`StatesRecvArmSendCtNoHdr`)

`AbiCallOk` proof for the `States.noHeaderReceived` (`tagWord = 7#64`, `0x05f0`) arm of
`statesRecvAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdr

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
  Relocatable add_ofNat_bound relocatable_authenticatorOwn relocatable_polyDecoderOwn
  relocatable_ptsToU64
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedHeaderReceivedOwn UnchunkedNoHeaderReceivedOwn
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  DecoderRecvWf LogFilterOff SpqrRecvCodeCtx SpqrRecvPlacement StatesWf resultErrNicheWord
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  NoHdrRecvHdrResOwn SpqrChunkedRecvContracts
  noHdrRecvHdrChunkSpec_frameX16 noHdrRecvHdrChunkSpec_frameX30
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
  WordsOwn codeCtx_statesRecv codeCtx_statesRecvJt
  messageOwn_expose_chunk messageOwn_expose_tag msgTagByte msgTagByte_ne_hdr
  ptsTo_eq_wordsOwn_zero stackNeed_bounds word64OfBytesLE_append_left word64OfBytesLE_mid
  wordsBytes wordsBytes_eq_zero wordsOwn_bupd_uninit_zero
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtPack (
  NoHdrTy noHdr_recv_gt noHdr_recv_hdr_eq noHdr_recv_hdr_nopanic
  noHdr_recv_lt noHdr_recv_non_hdr unchunkedHdrRecv_reloc_word0
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdrBlocks (
  noHdr_done_23e8 noHdr_epoch_gt noHdr_self_179c noHdr_still_2c58
  reaches_subAtom_focus
  subNoHdrDone subNoHdrDone_ok subNoHdrEntry subNoHdrEntry_ok subNoHdrMid subNoHdrMid_ok
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  noHdrRecvHdrChunkSpec_frameX16 noHdrRecvHdrChunkSpec_frameX30

/-! ## 1. Equal-Epoch Dispatch (`0x173c`) -/

set_option maxHeartbeats 400000 in
private theorem noHdr_eq_epoch {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : NoHdrTy F) (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (fullBs tailSelf : List (BitVec 8)) (Hrec : SepProp)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hsn_nohdr : contracts.noHdrSN ≤ stackNeed - 0x10a0)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr) (hx21 : r.x21 = selfPtr)
    (hx20 : r.x20 = msg.epoch) (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 0x710#64)
    (hx23 : r.x23 = msgPtr) (hx26 : r.x26 = (rb.sp - 0x10a0#64) + 0x818#64)
    (hx27 : r.x27 = (rb.sp - 0x10a0#64) + 0xa90#64)
    (hx16 : r.x16 = word64OfBytesLE fullBs 48)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (heq : msg.epoch = s.uc.epoch) (hwf : DecoderRecvWf s.receiving_hdr)
    (hnp : !((States.noHeaderReceived s).recv K msg).isPanic)
    (hpa : contracts.noHdrPN s ≤ physAvail) (hsa : contracts.noHdrSlN s ≤ slotsAvail)
    (hfull : fullBs.length = 456) (htself : tailSelf.length = 464) (hlog : logVal.toNat ≤ 1)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven1754 : pl.veneerAt statesRecvAtom.id 0x1754 = none)
    (hven1768 : pl.veneerAt statesRecvAtom.id 0x1768 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢
        UnchunkedNoHeaderReceivedOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x38#64) .full s.receiving_hdr) :
    let spF := rb.sp - 0x10a0#64
    let postOut := (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg
      (.noHeaderReceived s) msg (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail (statesRecvPhysNeed deps contracts (.noHeaderReceived s))
      (statesRecvSlotsNeed deps contracts (.noHeaderReceived s)) stackNeed).post rb rb
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x173c#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit spF 0x1b0 ∗ ptsToUninit (spF + 0x3a0#64) 0x370 ∗
       ptsToUninit (spF + 0x710#64) 0x380 ∗
       ptsTo (spF + 0xa90#64) .full fullBs ∗ ptsToUninit (spF + 0xc58#64) 0x3a8 ∗
       ptsToU64 selfPtr .full 7#64 ∗ ptsTo (selfPtr + 8#64) .full fullBs ∗
       ptsTo (selfPtr + 0x1d0#64) .full tailSelf ∗
       MessageOwn msgPtr dqMsg msg ∗
       ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
       FrameSavedOwn rb stackNeed ∗ m.Heap physAvail slotsAvail ∗ Hrec)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  intro spF postOut
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hself_recl :
      (ptsToU64 selfPtr .full 7#64 ∗
       (ptsTo (selfPtr + 8#64) .full fullBs ∗ ptsTo (selfPtr + 0x1d0#64) .full tailSelf)) ⊢
        |==> ptsToUninit selfPtr 0x3a0 :=
    bupd_uninit_join_zero (n1 := 8) (n2 := 920) (n := 0x3a0) selfPtr
      (bupd_uninit_u64 selfPtr 7#64)
      (bupd_uninit_join_off (o1 := 8) (o2 := 0x1d0) (n1 := 456) (n2 := 464) (n := 920) selfPtr
        (bupd_uninit_ptsTo (selfPtr + 8#64) fullBs hfull)
        (bupd_uninit_ptsTo (selfPtr + 0x1d0#64) tailSelf htself))
  by_cases hhdr : ∃ c : Chunk, msg.payload = .hdr c
  · rcases hhdr with ⟨chunk, hp_hdr⟩
    have hnp_call := noHdr_recv_hdr_nopanic heq hp_hdr hnp
    refine Reaches.mono_pre (show _ ⊢ _ by
      sep_rw [messageOwn_expose_chunk msgPtr dqMsg msg (Or.inl hp_hdr)]; exact Entails.rfl) ?_
    refine reaches_open_exists (fun restMsg => ?_) (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_pure_focus (φ := (msgPtr + 0x0a#64).toNat + 34 ≤ 2 ^ 64 ∧
      ((ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg (msgTagByte msg.payload) ∗
        ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗ restMsg) ⊢ MessageOwn msgPtr dqMsg msg))
      (fun ⟨hcbnd, hmsg_rec⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
    rw [hp_hdr]; dsimp only [msgTagByte]
    have hrecl_a90 := bupd_uninit_join_off (o1 := 0xa90) (o2 := 0xc58) (n1 := 456) (n2 := 0x3a8)
      (n := 0x570) spF (bupd_uninit_ptsTo (spF + 0xa90#64) fullBs hfull)
      (bupd_intro (ptsToUninit (spF + 0xc58#64) 0x3a8))
    refine reaches_bupd_focus hrecl_a90 ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_split_uninit_focus (spF + 0x3a0#64) 456 424 ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_split_uninit_focus (spF + 0x710#64) 480 416 ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have hr_eq : r =
        { r with
          sp := spF, x19 := outPtr, x21 := selfPtr, x20 := msg.epoch,
          x22 := spF + 0x710#64, x23 := msgPtr, x26 := spF + 0x818#64 } := by
      cases r; dsimp [spF] at hrsp hx19 hx21 hx20 hx22 hx23 hx26 ⊢
      simp [hrsp, hx19, hx21, hx20, hx22, hx23, hx26]
    have hfs : FrameSavedOwn rb stackNeed = (SavedRegsOwn rb ∗ StackBelow spF (stackNeed - 0x10a0)) := rfl
    rw [hr_eq, hfs]
    refine reaches_subAtom_focus statesRecvAtom subNoHdrMid 0x173c 0 hcode rfl subNoHdrMid_ok
      (fun hsub liftSym liftAtom => ?_)
    have hv18 : (shiftAtomPl pl statesRecvAtom.id subNoHdrMid.id 0x173c).veneerAt
        subNoHdrMid.id 0x18 = none := shiftAtomPl_veneer_none rfl hven1754
    have hv2c : (shiftAtomPl pl statesRecvAtom.id subNoHdrMid.id 0x173c).veneerAt
        subNoHdrMid.id 0x2c = none := shiftAtomPl_veneer_none rfl hven1768
    have ⟨h3a0_bnd570, h3a0_al8⟩ := sp_sub_add_bnd_al8 (off := 0x3a0) (sz := 456)
      hsp16 hsp_bnd (by decide) (by decide) (by decide) (by decide)
    have ⟨h710_bnd480, h710_al8⟩ := sp_sub_add_bnd_al8 (off := 0x710) (sz := 480)
      hsp16 hsp_bnd (by decide) (by decide) (by decide) (by decide)
    have h710_le : (spF + 0x710#64).toNat ≤ 18446744073709551136 := Nat.le_sub_of_add_le h710_bnd480
    have h3a0_le : (spF + 0x3a0#64).toNat ≤ 18446744073709551160 := Nat.le_sub_of_add_le h3a0_bnd570
    have hmsg_le : (msgPtr + 0x0a#64).toNat ≤ 18446744073709551582 := Nat.le_sub_of_add_le hcbnd
    have hmc_pure := memcpy_pure fullBs (spF + 0x3a0#64) (selfPtr + 8#64) 0x1c8#64 456 rfl hfull
      h3a0_bnd570 (add_ofNat_bound (n1 := 8) (n2 := 456) (by omega))
    sym_steps 6
    sym_call (liftSym (deps.memcpy_ok .full fullBs))
    refine reaches_bupd_focus hself_recl ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have hs_3a0 := hrec (spF + 0x3a0#64) h3a0_bnd570
    have hadj_3d8 : (spF + 0x3a0#64) + 0x38#64 = spF + 0x3d8#64 := by
      simp [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadj_3d8] at hs_3a0
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hs_3a0]; exact Entails.rfl) ?_
    refine Reaches.mono_pre
      (show _ ⊢ (CodeAtomLoaded subNoHdrMid (shiftAtomPl pl statesRecvAtom.id subNoHdrMid.id 0x173c) ∗ ctx) ∗ _
        by sep_frame; try exact Entails.rfl) ?_
    sym_steps 4
    sym_call (liftAtom (contracts.no_hdr_ok (spF + 0x710#64) (spF + 0x3a0#64) (msgPtr + 0x0a#64)
      dqMsg s msg.epoch chunk physAvail slotsAvail) (by decide))
    refine reaches_open_exists (fun pa' => ?_) (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_open_exists (fun sa' => ?_) (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_pure_focus (φ := physAvail - contracts.noHdrPN s ≤ pa' ∧
      slotsAvail - contracts.noHdrSlN s ≤ sa') (fun ⟨hpa', hsa'⟩ => ?_)
      (hperm := by sep_frame; try exact Entails.rfl)
    have hu_3a0 := bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x568) (n1 := 456) (n2 := 424)
      (n := 0x370) spF (bupd_intro (ptsToUninit (spF + 0x3a0#64) 456))
      (bupd_intro (ptsToUninit (spF + 0x568#64) 424))
    have hu_8f0 := bupd_uninit_join_off (o1 := 0x8f0) (o2 := 0xa90) (n1 := 416) (n2 := 0x570)
      (n := 0x710) spF (bupd_intro (ptsToUninit (spF + 0x8f0#64) 416))
      (bupd_intro (ptsToUninit (spF + 0xa90#64) 0x570))
    refine reaches_bupd_focus hu_3a0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_bupd_focus hu_8f0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have hmsg_rec' :
        (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
         ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗ restMsg) ⊢ MessageOwn msgPtr dqMsg msg := by
      rw [hp_hdr] at hmsg_rec; exact hmsg_rec
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_rec']; exact Entails.rfl) ?_
    rcases hres : s.recv_hdr_chunk msg.epoch chunk with (err | _) | (s' | hr)
    · -- `.error (.err err)` -> `0x1788`:
      dsimp only [NoHdrRecvHdrResOwn]
      refine reaches_open_exists (fun tail448 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
      refine reaches_pure_focus (φ := (spF + 0x710#64).toNat + 0x1e0 ≤ 2 ^ 64 ∧ tail448.length = 448)
        (fun ⟨hbnd710, ht448⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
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
        (show _ ⊢ (CodeAtomLoaded subNoHdrMid (shiftAtomPl pl statesRecvAtom.id subNoHdrMid.id 0x173c) ∗ ctx) ∗ _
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
          (bupd_uninit_join_off (o1 := 0x730) (o2 := 0x8f0) (n1 := 448) (n2 := 0x710) (n := 0x8d0) spF
            (bupd_uninit_ptsTo (spF + 0x730#64) tail448 ht448)
            (bupd_intro (ptsToUninit (spF + 0x8f0#64) 0x710))))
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
              m.Heap pa' sa' ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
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
      dsimp only [postOut, statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed, LogFilterOff]
      rw [noHdr_recv_hdr_eq heq hp_hdr, hres]; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      exact pure_sepConj_intro_left ⟨hpa', hsa'⟩
        (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (pure_sepConj_intro_left hlog Entails.rfl))))))
    · exact absurd (by rw [hres]; rfl : (s.recv_hdr_chunk msg.epoch chunk).isPanic = true)
        (by simpa using hnp_call)
    · -- `.ok (.stillReceiving s')`:
      dsimp only [NoHdrRecvHdrResOwn]
      refine reaches_open_exists (fun tail16 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
      refine reaches_pure_focus (φ := (spF + 0x710#64).toNat + 0x1e0 ≤ 2 ^ 64 ∧ tail16.length = 16 ∧
        DecoderRecvWf s'.receiving_hdr) (fun ⟨hbnd710, ht16, _⟩ => ?_)
        (hperm := by sep_frame; try exact Entails.rfl)
      have hrelNoHdr : Relocatable 456 (fun p =>
          UnchunkedNoHeaderReceivedOwn m.Block p .full s'.uc ∗
          PolyDecoderOwn m.Block (p + 0x38#64) .full s'.receiving_hdr) := by
        have huc : Relocatable 0x38 (fun p => UnchunkedNoHeaderReceivedOwn m.Block p .full s'.uc) := by
          unfold UnchunkedNoHeaderReceivedOwn
          exact Relocatable.bound_left (Relocatable.seq
            (relocatable_authenticatorOwn m.Block s'.uc.auth) (relocatable_ptsToU64 s'.uc.epoch))
        exact Relocatable.seq huc (relocatable_polyDecoderOwn m.Block s'.receiving_hdr)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      have hadj750 : spF + 0x750#64 = (spF + 0x718#64) + 0x38#64 := by
        simp [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hbnd718 : (spF + 0x718#64).toNat + 456 ≤ 2 ^ 64 := by
        have := add_ofNat_bound (ptr := spF + 0x710#64) (n1 := 8) (n2 := 456) (by omega)
        simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using this
      rw [hadj750]
      refine reaches_reloc_focus hrelNoHdr hbnd718 (fun bsS' Hs' hbsS' hrecS' => ?_)
        (hperm := by sep_frame; try exact Entails.rfl)
      rw [ptsTo_eq_wordsOwn_zero (spF + 0x718#64) 57 (by decide) hbsS']
      dsimp only [WordsOwn, EpilogueStageOwn, Nat.reduceAdd]
      simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine Reaches.mono_pre
        (show _ ⊢ (CodeAtomLoaded subNoHdrMid (shiftAtomPl pl statesRecvAtom.id subNoHdrMid.id 0x173c) ∗ ctx) ∗ _
          by sep_frame; try exact Entails.rfl) ?_
      sym_steps 7
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
      refine reaches_subAtom_focus statesRecvAtom subNoHdrDone 0x23d4 0 hcode rfl subNoHdrDone_ok
        (fun hsub2 _ _ => ?_)
      sym_steps 5
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
      have hw_back := (ptsTo_eq_wordsOwn_zero (spF + 0x718#64) 57 (by decide) hbsS').symm
      refine Reaches.mono_pre
        (by
          rw [← hw_back]
          dsimp only [WordsOwn, EpilogueStageOwn, FrameSavedOwn, Nat.reduceAdd]
          simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
          sep_frame; try sep_cancel)
        (noHdr_still_2c58 deps rb stackNeed outPtr s' bsS' tail16 Hs'
          (ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa' sa' ∗
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
          postOut w1b8 w1c0 b1d0 b1e0 w200 b210 b390
          hsp16 hsp_bnd hstk (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
          hout_al hout_bnd hbsS' ht16 hb1d0 hb1e0 hb210 hb390 hcode hven2d5c hrecS' ?_)
      dsimp only [postOut, statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed, LogFilterOff]
      rw [noHdr_recv_hdr_eq heq hp_hdr, hres]; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      exact pure_sepConj_intro_left ⟨hpa', hsa'⟩
        (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (pure_sepConj_intro_left hlog Entails.rfl))))))
    · -- `.ok (.done hr)`:
      dsimp only [NoHdrRecvHdrResOwn]
      refine reaches_pure_focus (φ := (spF + 0x710#64).toNat + 0x1e0 ≤ 2 ^ 64 ∧ DecoderRecvWf hr.receiving_ek)
        (fun ⟨hbnd710, _⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
      refine Reaches.mono_pre (show _ ⊢ _ by
        sep_rw [unchunkedHdrRecv_reloc_word0 m.Block (spF + 0x710#64) hr.uc]; exact Entails.rfl) ?_
      refine reaches_open_exists (fun bsUc => ?_) (hperm := by sep_frame; try exact Entails.rfl)
      refine reaches_open_exists (fun Huc => ?_) (hperm := by sep_frame; try exact Entails.rfl)
      refine reaches_pure_focus (φ := bsUc.length = 0x50 ∧
        word64OfBytesLE bsUc 0 ≠ vecNoneNicheWord ∧
        word64OfBytesLE bsUc 0 ≠ resultErrNicheWord ∧
        (∀ dst : BitVec 64, dst.toNat + 0x50 ≤ 2 ^ 64 →
          (ptsTo dst .full bsUc ∗ Huc) ⊢ UnchunkedHeaderReceivedOwn m.Block dst .full hr.uc))
        (fun ⟨hbsUc, hn1, hn2, hrecUc⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
      have hadj760 : (spF + 0x710#64) + 0x50#64 = spF + 0x760#64 := by
        simp [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hbnd760 : (spF + 0x760#64).toNat + 0x190 ≤ 2 ^ 64 := by
        have := add_ofNat_bound (ptr := spF + 0x710#64) (n1 := 0x50) (n2 := 0x190) (by omega)
        simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using this
      rw [hadj760]
      refine reaches_reloc_focus (relocatable_polyDecoderOwn m.Block hr.receiving_ek) hbnd760
        (fun bsDec Hdec hbsDec hrecDec => ?_) (hperm := by sep_frame; try exact Entails.rfl)
      let bsHr := bsUc ++ bsDec
      have hbsHr : bsHr.length = 480 := by simp [bsHr, hbsUc, hbsDec]
      have hmHr : (ptsTo (spF + 0x710#64) .full bsUc ∗ ptsTo (spF + 0x760#64) .full bsDec) =
          ptsTo (spF + 0x710#64) .full bsHr := by
        rw [← hadj760]; exact ptsTo_merge_zero (spF + 0x710#64) 0x50 bsUc bsDec hbsUc (by omega)
      have hw0_eq : word64OfBytesLE bsHr 0 = word64OfBytesLE bsUc 0 :=
        word64OfBytesLE_append_left (by omega)
      have hw0_n1 : word64OfBytesLE bsHr 0 ≠ vecNoneNicheWord := by rw [hw0_eq]; exact hn1
      have hw0_n2 : word64OfBytesLE bsHr 0 ≠ resultErrNicheWord := by rw [hw0_eq]; exact hn2
      have hrecHr : ∀ dst : BitVec 64, dst.toNat + 480 ≤ 2 ^ 64 →
          (ptsTo dst .full bsHr ∗ (Huc ∗ Hdec)) ⊢
            UnchunkedHeaderReceivedOwn m.Block dst .full hr.uc ∗
            PolyDecoderOwn m.Block (dst + 0x50#64) .full hr.receiving_ek := by
        intro dst hdst
        rw [← ptsTo_merge_zero dst 0x50 bsUc bsDec hbsUc (by omega)]
        refine Entails.trans (by sep_perm)
          (sepConj_mono (hrecUc dst (by omega))
            (hrecDec (dst + 0x50#64) (add_ofNat_bound (n1 := 0x50) (n2 := 0x190) (by omega))))
      refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [Entails.of_eq hmHr]; exact Entails.rfl) ?_
      rw [ptsTo_eq_wordsOwn_zero (spF + 0x710#64) 60 (by decide) hbsHr]
      dsimp only [WordsOwn, EpilogueStageOwn, Nat.reduceAdd]
      simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine Reaches.mono_pre
        (show _ ⊢ (CodeAtomLoaded subNoHdrMid (shiftAtomPl pl statesRecvAtom.id subNoHdrMid.id 0x173c) ∗ ctx) ∗ _
          by sep_frame; try exact Entails.rfl) ?_
      sym_steps 6
      sym_branch hbr1
      · rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
        refine reaches_subAtom_focus statesRecvAtom subNoHdrDone 0x23d4 0 hcode rfl subNoHdrDone_ok
          (fun hsub2 _ _ => ?_)
        sym_steps 4
        sym_branch hbr2
        · exfalso
          have heq_none : word64OfBytesLE bsHr 0 = vecNoneNicheWord := by
            revert hbr2; generalize word64OfBytesLE bsHr 0 = w; simp; intro hw1
            dsimp only [vecNoneNicheWord]; clear *- hw1; bv_omega
          exact hw0_n1 heq_none
        · rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
          refine Reaches.mono_pre
            (by
              dsimp only [WordsOwn, EpilogueStageOwn, FrameSavedOwn, Nat.reduceAdd]
              simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
              sep_frame; try sep_cancel)
            (noHdr_done_23e8 deps rb stackNeed outPtr dqLog logVal hr bsHr (Huc ∗ Hdec)
              (ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa' sa')
              postOut w1b8 w1c0 b1d0 b1e0 w200 b210 b390
              hsp16 hsp_bnd hstk (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
              hout_al hout_bnd hbsHr hlog hb1d0 hb1e0 hb210 hb390 hcode hven2d5c hrecHr ?_)
          dsimp only [postOut, statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed, LogFilterOff]
          rw [noHdr_recv_hdr_eq heq hp_hdr, hres]; dsimp only
          refine Entails.trans ?_ (sepExists_intro _ pa')
          refine Entails.trans ?_ (sepExists_intro _ sa')
          exact pure_sepConj_intro_left ⟨hpa', hsa'⟩
            (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (pure_sepConj_intro_left hlog Entails.rfl))))))
      · exfalso
        have heq_err : word64OfBytesLE bsHr 0 = resultErrNicheWord := by
          revert hbr1; generalize word64OfBytesLE bsHr 0 = w; simp; intro hw2
          dsimp only [resultErrNicheWord]; clear *- hw2; bv_omega
        exact hw0_n2 heq_err
  · -- Non-`.hdr` payload -> `0x179c` self-return:
    have hnot : ∀ c : Chunk, msg.payload ≠ .hdr c := fun c hc => hhdr ⟨c, hc⟩
    have hne1 := msgTagByte_ne_hdr hnot
    refine Reaches.mono_pre (show _ ⊢ _ by
      sep_rw [messageOwn_expose_tag msgPtr dqMsg msg]; exact Entails.rfl) ?_
    refine reaches_open_exists (fun restMsg => ?_) (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_pure_focus (φ := (ptsToU64 msgPtr dqMsg msg.epoch ∗
      ptsToU8 (msgPtr + 8#64) dqMsg (msgTagByte msg.payload) ∗ restMsg) ⊢ MessageOwn msgPtr dqMsg msg)
      (fun hmsg_rec => ?_) (hperm := by sep_frame; try exact Entails.rfl)
    have hr_eq : r =
        { r with
          sp := spF, x19 := outPtr, x23 := msgPtr,
          x27 := spF + 0xa90#64, x16 := word64OfBytesLE fullBs 48 } := by
      cases r; dsimp [spF] at hrsp hx19 hx23 hx27 hx16 ⊢; simp [hrsp, hx19, hx23, hx27, hx16]
    rw [hr_eq]
    refine reaches_subAtom_focus statesRecvAtom subNoHdrMid 0x173c 0 hcode rfl subNoHdrMid_ok
      (fun hsub _ _ => ?_)
    sym_steps 2
    sym_branch hbr_hdr
    · rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
      refine reaches_bupd_focus hself_recl ?_ (hperm := by sep_frame; try exact Entails.rfl)
      have hu_6f0 := bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 0x380)
        (n := 0x6f0) spF (bupd_intro (ptsToUninit (spF + 0x3a0#64) 0x370))
        (bupd_intro (ptsToUninit (spF + 0x710#64) 0x380))
      refine reaches_bupd_focus hu_6f0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
      refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_rec]; exact Entails.rfl) ?_
      refine Reaches.mono_pre (by sep_frame; try sep_cancel)
        (noHdr_self_179c deps rb stackNeed outPtr s fullBs Hrec
          (ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
          postOut w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
          hsp16 hsp_bnd hstk (by rfl) (by rfl) (by rfl) (by rfl) hout_al hout_bnd
          hfull hb1d0 hb1e0 hb210 hb390 hcode hven2d5c hrec ?_)
      dsimp only [postOut, statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed, LogFilterOff]
      rw [noHdr_recv_non_hdr heq hnot]
      refine Entails.trans ?_ (sepExists_intro _ physAvail)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩
        (Entails.trans (by sep_perm)
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (pure_sepConj_intro_left hlog Entails.rfl))))))
    · exfalso
      cases hp : msg.payload <;> simp [hp, msgTagByte] at hne1 <;>
        (revert hbr_hdr; simp [hp, msgTagByte])

/-! ## 2. Top-Level `noHeaderReceived` Arm Theorem -/

set_option maxHeartbeats 400000 in
/-- `AbiCallOk` for the `States.noHeaderReceived` (`tagWord = 7#64`, `0x05f0`) arm. -/
theorem arm_noHeaderReceived_ok_aux {F : ShaCompress} {K : MlKem}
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
        (statesRecvStackNeed deps contracts)) := by
  have hcode := codeCtx_statesRecv hctx
  have hjt := codeCtx_statesRecvJt hctx
  have ⟨hstk, hsn_dealloc, hsn_drop, hsn_nohdr, _⟩ := stackNeed_bounds deps contracts
  have hv600 := hpl.ven_states_recv 0x600 (by decide)
  have hv64c := hpl.ven_states_recv 0x64c (by decide)
  have hv660 := hpl.ven_states_recv 0x660 (by decide)
  have hv66c := hpl.ven_states_recv 0x66c (by decide)
  have hv1754 := hpl.ven_states_recv 0x1754 (by decide)
  have hv1768 := hpl.ven_states_recv 0x1768 (by decide)
  have hv2d5c := hpl.ven_states_recv 0x2d5c (by decide)
  apply AbiCallOk.of_exact_stack; intro rb hsp16
  let stackNeed := statesRecvStackNeed deps contracts
  dsimp only [statesRecvSpec]
  refine reaches_pure_focus (φ :=
    rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
    outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
    selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
    msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
    !((States.noHeaderReceived s).recv K msg).isPanic ∧
    statesRecvPhysNeed deps contracts (.noHeaderReceived s) ≤ physAvail ∧
    statesRecvSlotsNeed deps contracts (.noHeaderReceived s) ≤ slotsAvail)
    (fun ⟨hx0, hx1, hx2, _, hout_al, hout_bnd, _, hself_al, hself_bnd, _, _, _, hnp, hpa, hsa⟩ => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  have hst_open : StatesOwn m.Block selfPtr .full (.noHeaderReceived s) ⊢
      ∃ₛ tail : List (BitVec 8),
        ⌜selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 464⌝ ∗
        ptsToU64 selfPtr .full 7#64 ∗
        UnchunkedNoHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
        PolyDecoderOwn m.Block (selfPtr + 0x40#64) .full s.receiving_hdr ∗
        ptsTo (selfPtr + 0x1d0#64) .full tail := Entails.rfl
  have hlog_open : LogFilterOff pl dqLog logVal ⊢
      ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal := Entails.rfl
  refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hlog_open]; exact Entails.rfl) ?_
  refine reaches_pure_focus (φ := logVal.toNat ≤ 1) (fun hlog => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hst_open]; exact Entails.rfl) ?_
  refine reaches_open_exists (fun tailSelf => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_focus (φ := selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tailSelf.length = 464)
    (fun ⟨_, htself⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  rw [← hx1] at hself_bnd hself_al
  have htag_x1 : ptsToU64 selfPtr .full 7#64 = ptsToU64 rb.x1 .full 7#64 := by rw [hx1]
  refine Reaches.mono_pre (show _ ⊢ _ by rw [htag_x1]; sep_frame; try exact Entails.rfl)
    (prologue_dispatch_ok rb stackNeed 7#64 0x05f0#64 hsp16 hstk hself_bnd hself_al hcode hjt
      (by unfold ValidRecvTagEntry; simp)
      fun w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bnd => ?_)
  rw [hx0, hx1, hx2]; rw [hx1] at hself_bnd hself_al
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  refine reaches_to_uninit spF (bs := leBytes64 0#64 ++ spill424) 0x1b0 (by simp [hsp424]) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  unfold UnchunkedNoHeaderReceivedOwn
  refine reaches_pure_focus (φ := (selfPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64) (fun _ => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 48) (by omega))
    (fun bsAuth Hauth hbsAuth hrecAuth => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_hdr)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x40) (n2 := 0x190) (by omega))
    (fun bsDec Hdec hbsDec hrecDec => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  let fullBs := bsAuth ++ (leBytes64 s.uc.epoch ++ bsDec)
  have hfull : fullBs.length = 456 := by simp [fullBs, hbsAuth, hbsDec]
  have hw_ep : word64OfBytesLE fullBs 48 = s.uc.epoch := word64OfBytesLE_mid hbsAuth
  have hm_ep_dec :
      (ptsToU64 ((selfPtr + 8#64) + 0x30#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 0x40#64) .full bsDec) =
        ptsTo ((selfPtr + 8#64) + 0x30#64) .full (leBytes64 s.uc.epoch ++ bsDec) := by
    have hadj : (selfPtr + 8#64) + 0x30#64 + 8#64 = selfPtr + 0x40#64 := by
      simp [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [← hadj]
    exact ptsTo_merge_zero ((selfPtr + 8#64) + 0x30#64) 8 (leBytes64 s.uc.epoch) bsDec rfl
      (by simp only [leBytes64_length, hbsDec]; omega)
  have hm_self :
      (ptsTo (selfPtr + 8#64) .full bsAuth ∗
       (ptsToU64 ((selfPtr + 8#64) + 0x30#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 0x40#64) .full bsDec)) =
        ptsTo (selfPtr + 8#64) .full fullBs := by
    rw [hm_ep_dec]
    exact ptsTo_merge_zero (selfPtr + 8#64) 0x30 bsAuth (leBytes64 s.uc.epoch ++ bsDec) hbsAuth
      (by simp only [List.length_append, leBytes64_length, hbsAuth, hbsDec]; omega)
  have hrecFull : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ (Hauth ∗ Hdec)) ⊢
        UnchunkedNoHeaderReceivedOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x38#64) .full s.receiving_hdr := by
    intro dst hdst
    rw [← ptsTo_merge_zero dst 0x30 bsAuth (leBytes64 s.uc.epoch ++ bsDec) hbsAuth
          (by simp only [List.length_append, leBytes64_length, hbsAuth, hbsDec]; omega),
        ← ptsTo_merge_zero (dst + 0x30#64) 8 (leBytes64 s.uc.epoch) bsDec rfl
          (by simp only [leBytes64_length, hbsDec]; omega)]
    have hadj : (dst + 0x30#64) + 8#64 = dst + 0x38#64 := by simp [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadj]
    unfold UnchunkedNoHeaderReceivedOwn
    refine Entails.trans (by sep_perm)
      (sepConj_mono
        (pure_sepConj_intro_left (by omega)
          (sepConj_mono (hrecAuth dst (by omega)) Entails.rfl))
        (hrecDec (dst + 0x38#64) (add_ofNat_bound (ptr := dst) (n1 := 0x38) (n2 := 0x190) (by omega))))
  refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [Entails.of_eq hm_self]; exact Entails.rfl) ?_
  refine reaches_split_uninit_focus (spF + 0xa90#64) 456 936 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [messageOwn_expose_tag msgPtr dqMsg msg]; exact Entails.rfl) ?_
  refine reaches_open_exists (fun restMsg0 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_focus (φ := (ptsToU64 msgPtr dqMsg msg.epoch ∗
    ptsToU8 (msgPtr + 8#64) dqMsg (msgTagByte msg.payload) ∗ restMsg0) ⊢ MessageOwn msgPtr dqMsg msg)
    (fun hmsg_rec0 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  dsimp only [FrameSavedOwn]
  refine reaches_subAtom_focus statesRecvAtom subNoHdrEntry 0x05f0 0 hcode rfl subNoHdrEntry_ok
    (fun hsub liftSym _ => ?_)
  have hv10 : (shiftAtomPl pl statesRecvAtom.id subNoHdrEntry.id 0x05f0).veneerAt subNoHdrEntry.id 0x10 = none :=
    shiftAtomPl_veneer_none rfl hv600
  have ⟨ha90_bnd, _⟩ := sp_sub_add_bnd_al8 (off := 0xa90) (sz := 456)
    hsp16 hsp_bnd (by decide) (by decide) (by decide) (by decide)
  have hmc0 := memcpy_pure fullBs (spF + 0xa90#64) (selfPtr + 8#64) 0x1c8#64 456 rfl hfull
    ha90_bnd (add_ofNat_bound (n1 := 8) (n2 := 456) (by omega))
  sym_steps 4
  sym_call (liftSym (deps.memcpy_ok .full fullBs))
  have hself_recl :
      (ptsToU64 selfPtr .full 7#64 ∗
       (ptsTo (selfPtr + 8#64) .full fullBs ∗ ptsTo (selfPtr + 0x1d0#64) .full tailSelf)) ⊢
        |==> ptsToUninit selfPtr 0x3a0 :=
    bupd_uninit_join_zero (n1 := 8) (n2 := 920) (n := 0x3a0) selfPtr (bupd_uninit_u64 selfPtr 7#64)
      (bupd_uninit_join_off (o1 := 8) (o2 := 0x1d0) (n1 := 456) (n2 := 464) (n := 920) selfPtr
        (bupd_uninit_ptsTo (selfPtr + 8#64) fullBs hfull)
        (bupd_uninit_ptsTo (selfPtr + 0x1d0#64) tailSelf htself))
  have hsplit_a90 :
      ptsTo ((rb.sp - 0x10a0#64) + 0xa90#64) .full fullBs =
        (ptsTo ((rb.sp - 0x10a0#64) + 0xa90#64) .full bsAuth ∗
         ptsToU64 ((rb.sp - 0x10a0#64) + 0xac0#64) .full s.uc.epoch ∗
         ptsTo ((rb.sp - 0x10a0#64) + 0xac8#64) .full bsDec) := by
    have hm2 := ptsTo_merge_off (rb.sp - 0x10a0#64) 0xac0 0xac8 (leBytes64 s.uc.epoch) bsDec
      rfl (by simp only [leBytes64_length, hbsDec]; omega)
    have hm1 := ptsTo_merge_off (rb.sp - 0x10a0#64) 0xa90 0xac0 bsAuth
      (leBytes64 s.uc.epoch ++ bsDec) (by omega)
      (by simp only [List.length_append, leBytes64_length, hbsAuth, hbsDec]; omega)
    dsimp only [ptsToU64, fullBs]; rw [hm2, hm1]
  rw [hsplit_a90]
  rcases epoch_trichotomy msg.epoch s.uc.epoch with heq | hgt | hlt
  · sym_steps 5
    try simp only [heq, BitVec.le_refl, decide_true]
    sym_steps 2
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [Entails.of_eq hsplit_a90.symm]; exact Entails.rfl) ?_
    rw [heq] at hmsg_rec0
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_rec0]; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [FrameSavedOwn]; sep_frame; try sep_cancel)
      (noHdr_eq_epoch deps contracts rb stackNeed outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail fullBs tailSelf (Hauth ∗ Hdec)
        w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp16 hsp_bnd hstk hsn_nohdr (by rfl) (by rfl) (by rfl) (by exact heq.symm)
        (by rfl) (by rfl) (by rfl) (by rfl) (by exact hw_ep.symm)
        hout_al hout_bnd hself_bnd
        heq hwf hnp hpa hsa hfull htself hlog hb1d0 hb1e0 hb210 hb390
        hcode hv1754 hv1768 hv2d5c hrecFull)
  · have ⟨hd_lt, hd_le, hd_le2, hd_eq⟩ := epoch_gt_decide hgt
    sym_steps 5
    try simp only [hd_lt, hd_le, hd_le2, hd_eq]
    sym_steps 4
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_rec0]; exact Entails.rfl) ?_
    refine reaches_bupd_focus hself_recl ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have hu_a90_lo := bupd_uninit_join_zero (n1 := 0x1b0) (n2 := 0x8e0) (n := 0xa90) spF
      (bupd_intro (ptsToUninit spF 0x1b0))
      (bupd_uninit_join_off (o1 := 0x1b0) (o2 := 0x3a0) (n1 := 496) (n2 := 0x6f0) (n := 0x8e0) spF
        (epilogueStage_reclaim spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 hb1d0 hb1e0 hb210 hb390)
        (bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 0x380) (n := 0x6f0)
          spF (bupd_intro (ptsToUninit (spF + 0x3a0#64) 0x370))
          (bupd_intro (ptsToUninit (spF + 0x710#64) 0x380))))
    refine reaches_bupd_focus hu_a90_lo ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_bupd_focus (bupd_uninit_u64 (spF + 0xac0#64) s.uc.epoch) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    have ha_rec := hrecAuth (spF + 0xa90#64) (by omega)
    have hd_rec := hrecDec (spF + 0xac8#64) (by
      have := add_ofNat_bound (ptr := spF + 0xa90#64) (n1 := 0x38) (n2 := 0x190) (by omega)
      simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using this)
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [ha_rec]; exact Entails.rfl) ?_
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hd_rec]; exact Entails.rfl) ?_
    refine Reaches.mono_pre
      (by dsimp only [FrameSavedOwn]; sep_frame; try sep_cancel)
      (noHdr_epoch_gt deps rb stackNeed outPtr msg.epoch s physAvail slotsAvail
        (ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗
          ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
        ((statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.noHeaderReceived s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal) physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.noHeaderReceived s))
          (statesRecvSlotsNeed deps contracts (.noHeaderReceived s)) stackNeed).post rb rb)
        hsp16 hsp_bnd hstk hsn_dealloc hsn_drop (by rfl) (by rfl) (by rfl) hout_bnd
        hcode hv64c hv660 hv66c ?_)
    intro pa' hpa'
    dsimp only [statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed, LogFilterOff]
    rw [noHdr_recv_gt hgt]
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩
      (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (pure_sepConj_intro_left hlog Entails.rfl))))))
  · have ⟨hd_lt, hd_le, hd_le2, hd_eq⟩ := epoch_lt_decide hlt
    sym_steps 5
    try simp only [hd_lt, hd_le, hd_le2, hd_eq]
    sym_steps 4
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [Entails.of_eq hsplit_a90.symm]; exact Entails.rfl) ?_
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_rec0]; exact Entails.rfl) ?_
    refine reaches_bupd_focus hself_recl ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have hu_6f0 := bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 0x380)
      (n := 0x6f0) spF (bupd_intro (ptsToUninit (spF + 0x3a0#64) 0x370))
      (bupd_intro (ptsToUninit (spF + 0x710#64) 0x380))
    refine reaches_bupd_focus hu_6f0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine Reaches.mono_pre
      (by dsimp only [FrameSavedOwn]; sep_frame; try sep_cancel)
      (noHdr_self_179c deps rb stackNeed outPtr s fullBs (Hauth ∗ Hdec)
        (ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗
          ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
        ((statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.noHeaderReceived s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal) physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.noHeaderReceived s))
          (statesRecvSlotsNeed deps contracts (.noHeaderReceived s)) stackNeed).post rb rb)
        w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp16 hsp_bnd hstk (by rfl) (by rfl) (by rfl) (by exact hw_ep.symm) hout_al hout_bnd
        hfull hb1d0 hb1e0 hb210 hb390 hcode hv2d5c hrecFull ?_)
    dsimp only [statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed, LogFilterOff]
    rw [noHdr_recv_lt hlt]
    refine Entails.trans ?_ (sepExists_intro _ physAvail)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩
      (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (pure_sepConj_intro_left hlog Entails.rfl))))))

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdr
