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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Aux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1PostAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Post

/-!
# SPQR v1.6.0 `States::recv` `SendEk::EkSentCt1Received` Arm (`StatesRecvArmEkSentCt1`)

Proves `arm_ekSentCt1Received_ok` (`tagWord = 6#64`, `0x0118`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_mono sepConj_mono_right sepExists_mono
  pure_sepConj_intro_left
)
open Carbon.Pure (leBytes128_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chunk Message MlKem spqrPolyApi spqrAuthApi States StatesResult
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMaxLogLevelFilterSym ChunkOwn MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedEkSentCt1ReceivedOwn StatesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf StatesRootKeyMaxOk DecoderRecvWf LogFilterOff
  statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts
  ekSentCt1RecvRecvCt2ChunkSpec_frameX16 ekSentCt1RecvRecvCt2ChunkSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  sp_sub_add_bnd_al8 memcpy_pure leBytes128_append64_simp
  epoch_trichotomy epoch_gt_decide epoch_lt_decide
  reaches_open_exists
  reaches_mat_uninit_focus reaches_split_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_veneer_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 FrameSavedOwn EpilogueStageOwn ValidRecvTagEntry prologue_dispatch_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms (
  ekSentEntrySubAtom ekSentEntrySubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2 (
  ekSentAd0SubAtom ekSentAd0SubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (
  Words8 Words53 Words63 bs_words53
  Words8.toBytes_length Words53.toBytes_length Words63.toBytes_length
  sendEk_callee_stack_bounds epiloguePayload456 epiloguePayload504
  reaches_pure_in reaches_msg_epoch reaches_msg_ct2
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux (
  reaches_subAtom_in w8BytesB w8BytesB_length
  w63_s0 w63_s1 w63_s2 w63_s3
  w63_s0_length w63_s1_length w63_s2_length w63_s3_length
  ptsTo_words63_off extract_append64_lo extract_append64_hi reaches_refold_words63
  reaches_statesRecv_post
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Aux (
  reaches_reloc_ekSentCt1_words exit_0x01a0_drop_ekSentCt1 ekSent_self_0x0ca0_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1PostAux (
  word128_off16 word128_off16_rest
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Post (
  ekSent_err_0x0b14_ok ekSent_still_0x0b14_ok ekSent_done_0x0b14_ok
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  ekSentCt1RecvRecvCt2ChunkSpec_frameX16 ekSentCt1RecvRecvCt2ChunkSpec_frameX30
  Words8.toBytes_length Words53.toBytes_length Words63.toBytes_length
  w8BytesB_length w63_s0_length w63_s1_length w63_s2_length w63_s3_length

/-! ## 1. Equal-Epoch `.ct2` Call (`0x0ae4`) & Top-Level `arm_ekSentCt1Received_ok` (`0x0118`) -/

private theorem ekSent_ct2_call_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (physAvail slotsAvail : Nat)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (chunk : Chunk) (c : Words63) (Hself : SepProp) (selfTail : List (BitVec 8)) (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
      ptsToU64 selfPtr .full 6#64 ∗
      ptsTo (selfPtr + 8#64) .full c.toBytes ∗
      ptsTo (selfPtr + 512#64) .full selfTail ∗ Hself ∗
      ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
      ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
      ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
      FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
      m.Heap physAvail slotsAvail ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts)
    (hek_sn : contracts.ekSentCt1SN ≤ statesRecvStackNeed deps contracts - 0x10a0)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (htail : selfTail.length = 416)
    (hmsg_bnd : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hwf : DecoderRecvWf s.receiving_ct2)
    (hrk : s.uc.auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hnp_call : !(s.recv_ct2_chunk K s.uc.epoch chunk).isPanic)
    (hpn : contracts.ekSentCt1PN s ≤ physAvail) (hsln : contracts.ekSentCt1SlN s ≤ slotsAvail)
    (hlog_le : logVal.toNat ≤ 1)
    (hself_rec : ∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 →
      (ptsTo dst .full c.toBytes ∗ Hself) ⊢ ChunkedEkSentCt1ReceivedOwn m.Block dst .full s)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven_afc : pl.veneerAt statesRecvAtom.id 0xafc = none)
    (hven_b10 : pl.veneerAt statesRecvAtom.id 0xb10 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx8 : r.x8 = selfPtr + 8#64 := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hx20 : r.x20 = (rb.sp - 0x10a0#64) + 1192#64 := by rfl)
    (hx23 : r.x23 = msgPtr := by rfl)
    (hx24 : r.x24 = s.uc.epoch := by rfl)
    (hx25 : r.x25 = (rb.sp - 0x10a0#64) + 928#64 := by rfl) :
    let resRecv : StatesResult _ := do
      let res ← s.recv_ct2_chunk K s.uc.epoch chunk
      match res with
      | .stillReceiving s' => .ok { key := none, state := States.ekSentCt1Received s' }
      | .done (s', sec) => .ok { key := some sec, state := States.noHeaderReceived s' }
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0xae4#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - contracts.ekSentCt1PN s ≤ pa ∧ slotsAvail - contracts.ekSentCt1SlN s ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full resRecv ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗
          (ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗ ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗
           LogFilterOff pl dqLog logVal ∗ postRest))) := by
  intro resRecv
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  refine reaches_split_uninit_focus (spF + 0x3a0#64) 504 376 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (spF + 0x710#64) 504 392 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((spF + 0x710#64) + 504#64) 376 16 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (spF + 0xa90#64) 16 0x560 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_mat_uninit_focus (spF + 2688#64) 16 (fun a80Bs ha80 => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_mat_uninit_focus (spF + 2704#64) 16 (fun a90Bs ha90 => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  have hr : r =
      { r with
        sp := spF, x8 := selfPtr + 8#64, x19 := outPtr, x20 := spF + 1192#64,
        x23 := msgPtr, x24 := s.uc.epoch, x25 := spF + 928#64 } := by
    cases r; dsimp only at hrsp hx8 hx19 hx20 hx23 hx24 hx25 ⊢
    subst hrsp hx8 hx19 hx20 hx23 hx24 hx25; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom ekSentAd0SubAtom 0xad0 0x14 hcode rfl
    ekSentAd0SubAtom_ok fun _ liftSym liftAtom => ?_
  have hv_afc : (shiftAtomPl pl statesRecvAtom.id ekSentAd0SubAtom.id 0xad0).veneerAt
      ekSentAd0SubAtom.id 0x2c = none := shiftAtomPl_veneer_none rfl hven_afc
  have hv_b10 : (shiftAtomPl pl statesRecvAtom.id ekSentAd0SubAtom.id 0xad0).veneerAt
      ekSentAd0SubAtom.id 0x40 = none := shiftAtomPl_veneer_none rfl hven_b10
  have h3a0_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x3a0) (sz := 504)
    (by decide) (by decide) (by decide) (by decide)
  have h710_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x710) (sz := 504)
    (by decide) (by decide) (by decide) (by decide)
  have hchunk_bnd : (msgPtr + 10#64).toNat + 34 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  obtain ⟨hmp1, hmp2, hmp3⟩ := memcpy_pure c.toBytes ((rb.sp - 0x10a0#64) + 1808#64)
    (selfPtr + 8#64) 504#64 504 (by decide) (by simp) h710_al.1 (add_ofNat_bound (by omega))
  have hmc_sn : 0 ≤ statesRecvStackNeed deps contracts - 4256 := Nat.zero_le _
  dsimp only [spF]; unfold FrameSavedOwn
  sym_block 6
  sym_call (liftSym (deps.memcpy_ok .full c.toBytes))
  have hself_free : (ptsToU64 selfPtr .full 6#64 ∗ ptsTo (selfPtr + 8#64) .full c.toBytes ∗
      ptsTo (selfPtr + 512#64) .full selfTail) ⊢ |==> ptsToUninit selfPtr 0x3a0 := by
    have j := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 512) (n1 := 504) (n2 := 416) (n := 920)
      (bupd_uninit_ptsTo _ c.toBytes (by simp)) (bupd_uninit_ptsTo _ selfTail htail)
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 0x3a0) (bupd_uninit_u64 _ _) j
  refine reaches_bupd_focus hself_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
  have h710_own := hself_rec ((rb.sp - 0x10a0#64) + 1808#64) h710_al.1
  refine Reaches.mono_pre (by sep_rw [h710_own]; exact Entails.rfl) ?_
  sym_block 4
  sym_call (liftAtom (contracts.ek_sent_ct1_ok ((rb.sp - 0x10a0#64) + 928#64)
    ((rb.sp - 0x10a0#64) + 1808#64) (msgPtr + 10#64)
    dqMsg s s.uc.epoch chunk physAvail slotsAvail) (by decide))
  have hpc_b14 : (shiftAtomPl pl statesRecvAtom.id ekSentAd0SubAtom.id 0xad0).atomAddr
      ekSentAd0SubAtom.id + 0x44#64 = pl.atomAddr statesRecvAtom.id + 0xb14#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_b14]
  refine reaches_open_exists (fun paAfter => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun saAfter => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in
    (physAvail - contracts.ekSentCt1PN s ≤ paAfter ∧
      slotsAvail - contracts.ekSentCt1SlN s ≤ saAfter)
    fun ⟨hpa, hsa⟩ => ?_
  cases hres : s.recv_ct2_chunk K s.uc.epoch chunk with
  | error e =>
    cases e with
    | panic p =>
      exfalso; rw [hres] at hnp_call
      simp [StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_call
    | err err =>
      have hres_eq : resRecv = .error (.err err) := by
        dsimp only [resRecv]; simp [hres, Bind.bind, Except.bind]
      rw [hres_eq]
      have hlog_restore : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
          LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
      refine Reaches.mono_pre (by sep_rw [hlog_restore]; exact Entails.rfl) ?_
      exact ekSent_err_0x0b14_ok rb (statesRecvStackNeed deps contracts)
        (physAvail - contracts.ekSentCt1PN s) (slotsAvail - contracts.ekSentCt1SlN s) paAfter saAfter
        outPtr selfPtr err sp53 b1d0 b1e0 w200 b210 b390
        (by unfold FrameSavedOwn; sep_cancel)
        hsp hsp_bound hstk rfl rfl hout_al hout_bnd hpa hsa
        hb1d0 hb1e0 hb210 hb390 ha80 ha90 hcode
  | ok v =>
    cases v with
    | stillReceiving s' =>
      have hres_eq : resRecv = .ok { key := none, state := .ekSentCt1Received s' } := by
        dsimp only [resRecv]; simp [hres, Bind.bind, Except.bind]
      rw [hres_eq]
      have hlog_restore : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
          LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
      refine Reaches.mono_pre (by sep_rw [hlog_restore]; exact Entails.rfl) ?_
      exact ekSent_still_0x0b14_ok deps rb (statesRecvStackNeed deps contracts)
        (physAvail - contracts.ekSentCt1PN s) (slotsAvail - contracts.ekSentCt1SlN s) paAfter saAfter
        outPtr selfPtr s' sp53 b1d0 b1e0 w200 b210 b390
        (by unfold FrameSavedOwn; sep_cancel)
        hsp hsp_bound hstk rfl rfl rfl rfl hout_al hout_bnd hpa hsa
        hb1d0 hb1e0 hb210 hb390 ha80 ha90 hcode hven2d5c
    | done pair =>
      rcases pair with ⟨nhr, sec⟩
      have hres_eq : resRecv = .ok { key := some sec, state := .noHeaderReceived nhr } := by
        dsimp only [resRecv]; simp [hres, Bind.bind, Except.bind]
      rw [hres_eq]
      refine Reaches.mono_post ?_
        (ekSent_done_0x0b14_ok deps rb (statesRecvStackNeed deps contracts)
          (physAvail - contracts.ekSentCt1PN s) (slotsAvail - contracts.ekSentCt1SlN s) paAfter saAfter
          outPtr selfPtr dqLog logVal nhr sec sp53 b1d0 b1e0 w200 b210 b390
          (by unfold FrameSavedOwn; sep_cancel; exact Entails.rfl)
          hsp hsp_bound hstk rfl rfl rfl rfl hout_al hout_bnd hpa hsa hlog_le
          hb1d0 hb1e0 hb210 hb390 ha80 ha90 hcode hven2d5c)
      intro _
      exact sepConj_mono_right _ (sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepExists_mono fun _ => sepExists_mono fun _ =>
            sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (by sep_perm))))))))

theorem arm_ekSentCt1Received_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.ekSentCt1Received s))
    (hrk : StatesRootKeyMaxOk (.ekSentCt1Received s) ∨ physAvail ≤ MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ekSentCt1Received s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ekSentCt1Received s))
        (statesRecvSlotsNeed deps contracts (.ekSentCt1Received s))
        (statesRecvStackNeed deps contracts)) := by
  have hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hven1e4 := hpl.ven_states_recv 0x1e4 (by decide)
  have hven_afc := hpl.ven_states_recv 0xafc (by decide)
  have hven_b10 := hpl.ven_states_recv 0xb10 (by decide)
  have hven2d5c := hpl.ven_states_recv 0x2d5c (by decide)
  obtain ⟨hstk, _, _, hdrop_sn, _, _, _, hek_sn⟩ := sendEk_callee_stack_bounds deps contracts
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed]
  refine reaches_statesRecv_post ?_
  refine reaches_pure_in
    (rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      !((States.ekSentCt1Received s : States spqrPolyApi (spqrAuthApi F)).recv K msg).isPanic ∧
      contracts.ekSentCt1PN s ≤ physAvail ∧ contracts.ekSentCt1SlN s ≤ slotsAvail)
    fun ⟨hx0, hx1, hx2, _, hout_al, hout_bnd, _, hself_al, hself_bnd,
      _, _, hmsg_bnd, hno_panic, hpn, hsln⟩ => ?_
  subst hx0 hx1 hx2
  have hlog_open : LogFilterOff pl dqLog logVal ⊢
      ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal := Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hlog_open]; exact Entails.rfl) ?_
  refine reaches_pure_in (logVal.toNat ≤ 1) fun hlog_le => ?_
  have hlog_restore : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
      LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
  dsimp only [StatesOwn]
  refine reaches_open_exists (fun selfTail => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in (rb.x1.toNat + 0x3a0 ≤ 2 ^ 64 ∧ selfTail.length = 416) fun ⟨_, htail⟩ => ?_
  refine reaches_reloc_ekSentCt1_words m.Block (rb.x1 + 8#64) s (add_ofNat_bound (by omega))
    fun c Hself hc_ep _ _ hself_rec => ?_
  have hc_eta : ({ c with b1 := { c.b1 with w4 := s.uc.epoch } } : Words63) = c := by
    cases c with | mk b0 b1 b2 b3 b4 b5 b6 w0 w1 w2 w3 w4 w5 w6 =>
    cases b1; dsimp only at hc_ep ⊢; subst hc_ep; rfl
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (prologue_dispatch_ok rb (statesRecvStackNeed deps contracts) 6#64 0x0118#64
      hsp hstk hself_bnd hself_al hcode hjt (by unfold ValidRecvTagEntry; simp)
      fun w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bound => ?_)
  rcases bs_words53 hsp424 with ⟨sp53, rfl⟩
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  refine reaches_msg_epoch rb.x2 dqMsg msg fun Hmsg hmsg_restore => ?_
  refine reaches_subAtom_in statesRecvAtom ekSentEntrySubAtom 0x118 0 hcode rfl
    ekSentEntrySubAtom_ok fun _ _ _ => ?_
  unfold EpilogueStageOwn
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsTo_words63_off rb.x1 8 136 264 392 c rfl rfl rfl)]
    exact Entails.rfl) ?_
  dsimp only [spF, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
  simp only [List.append_assoc]
  sym_block 31
  refine Reaches.mono_pre (by sep_rw [hmsg_restore]; exact Entails.rfl) ?_
  rw [hc_ep]
  rcases epoch_trichotomy msg.epoch s.uc.epoch with hep_eq | hep_gt | hep_lt
  · -- `=` (`msg.epoch = s.uc.epoch`) -> `0x0ae4`
    rw [hep_eq]
    have hle_refl : decide (s.uc.epoch ≤ s.uc.epoch) = true := decide_eq_true (BitVec.le_refl _)
    simp only [hle_refl, ↓reduceIte]
    sym_block 1
    have hpc_ae4 : (shiftAtomPl pl statesRecvAtom.id ekSentEntrySubAtom.id 0x118).atomAddr
        ekSentEntrySubAtom.id + 0x9cc#64 = pl.atomAddr statesRecvAtom.id + 0xae4#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_ae4]
    refine reaches_msg_ct2 rb.x2 dqMsg msg (fun chunk Hmsg_rest hp_ct2 hmsg_rec2 => ?_)
      (fun tag Hmsg_rest hb6 hnot_ct2 hmsg_rec2 => ?_)
    · -- `.ct2 chunk` -> `ekSent_ct2_call_ok`
      have hrecv_eq : (States.ekSentCt1Received s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
          (do let res ← s.recv_ct2_chunk K s.uc.epoch chunk
              match res with
              | .stillReceiving s' => .ok { key := none, state := .ekSentCt1Received s' }
              | .done (s', sec) => .ok { key := some sec, state := .noHeaderReceived s' }) := by
        simp [States.recv,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch,
          hep_eq, hp_ct2, Bind.bind, Except.bind]
        cases s.recv_ct2_chunk K s.uc.epoch chunk with
        | error _ => rfl
        | ok res => cases res <;> rfl
      rw [hrecv_eq] at hno_panic ⊢
      have hnp_call : !(s.recv_ct2_chunk K s.uc.epoch chunk).isPanic = true := by
        cases h : s.recv_ct2_chunk K s.uc.epoch chunk with
        | ok v => cases v <;> rfl
        | error e => cases e <;> simp [h, Bind.bind, Except.bind, StatesResult.isPanic,
            CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hno_panic ⊢
      refine reaches_refold_words63 rb.x1 8 136 264 392
        { c with b1 := { c.b1 with w4 := s.uc.epoch } } rfl rfl rfl (hk := ?_)
      rw [hc_eta]
      refine Reaches.mono_post ?_
        (ekSent_ct2_call_ok deps contracts rb physAvail slotsAvail
          rb.x0 rb.x1 rb.x2 dqMsg dqLog logVal s chunk c Hself selfTail sp53 b1d0 b1e0 w200 b210 b390
          (postRest := ptsToU64 rb.x2 dqMsg msg.epoch ∗ Hmsg_rest)
          (by unfold EpilogueStageOwn; sep_cancel)
          hsp hsp_bound hstk hek_sn hout_al hout_bnd hself_bnd htail hmsg_bnd
          hwf hrk hnp_call hpn hsln hlog_le hself_rec
          hb1d0 hb1e0 hb210 hb390 hcode hven_afc hven_b10 hven2d5c)
      intro _
      exact sepConj_mono_right _ (sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepExists_mono fun _ => sepExists_mono fun _ =>
            sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (by
                refine Entails.trans (by sep_perm : _ ⊢
                  (ptsToU64 rb.x2 dqMsg msg.epoch ∗ ptsToU8 (rb.x2 + 8#64) dqMsg 6#8 ∗
                   ChunkOwn (rb.x2 + 10#64) dqMsg chunk ∗ Hmsg_rest) ∗ LogFilterOff pl dqLog logVal) ?_
                exact sepConj_mono hmsg_rec2 Entails.rfl))))))))
    · -- non-`.ct2` -> `0x0ca0`
      have hrecv_eq : (States.ekSentCt1Received s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
          .ok { key := none, state := .ekSentCt1Received s } := by
        cases hpay : msg.payload with
        | ct2 c0 => exact False.elim (hnot_ct2 c0 hpay)
        | _ => simp [States.recv,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch, hep_eq, hpay]
      rw [hrecv_eq]
      refine reaches_subAtom_in statesRecvAtom ekSentAd0SubAtom 0xad0 0x14 hcode rfl
        ekSentAd0SubAtom_ok fun _ _ _ => ?_
      sym_block 2
      sym_branch hbr_tag
      · have hpc_ca0 : (shiftAtomPl pl statesRecvAtom.id ekSentAd0SubAtom.id 0xad0).atomAddr
            ekSentAd0SubAtom.id + 0x1d0#64 = pl.atomAddr statesRecvAtom.id + 0xca0#64 := by
          rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
        rw [hpc_ca0]
        refine Reaches.mono_pre (by sep_rw [hmsg_rec2, hlog_restore]; exact Entails.rfl) ?_
        exact ekSent_self_0x0ca0_ok deps rb (statesRecvStackNeed deps contracts)
          (physAvail - contracts.ekSentCt1PN s) (slotsAvail - contracts.ekSentCt1SlN s) physAvail slotsAvail
          rb.x0 rb.x1 s c Hself selfTail sp53 b1d0 b1e0 w200 b210 b390
          (by unfold EpilogueStageOwn; dsimp only [w63_s1, w63_s2, w63_s3, w8BytesB]; simp only [List.append_assoc]; sep_cancel)
          (by simp only [w63_s0, w8BytesB, List.append_assoc, hc_ep]) rfl rfl rfl
          hsp hsp_bound hstk hout_al hout_bnd hself_al hself_bnd htail
          (Nat.sub_le _ _) (Nat.sub_le _ _) hself_rec hb1d0 hb1e0 hb210 hb390 hcode hven2d5c
          (hpay_eq := by
            dsimp only [epiloguePayload504, epiloguePayload456, Words63.toBytes, Words8.toBytes]
            set_option linter.unusedSimpArgs false in
            simp only [word128_off16, word128_off16_rest,
              Carbon.word128OfBytesLE_leBytes64_append_leBytes64,
              leBytes128_append, leBytes128_append64_simp, BitVec.or_self,
              extract_append64_lo, extract_append64_hi, List.append_assoc, hc_ep])
      · exfalso
        simp only [bne_eq_false_iff_eq] at hbr_tag
        have hlt8 := tag.isLt
        have htag : tag.toNat = 6 := by
          have := congrArg BitVec.toNat hbr_tag
          simp at this; omega
        have hbv : tag = 6#8 := BitVec.eq_of_toNat_eq htag
        rw [hbv] at hb6; cases hb6
  · -- `>` (`s.uc.epoch < msg.epoch`) -> `0x01a0`
    have hrecv_eq : (States.ekSentCt1Received s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
        .error (.err (.epochOutOfRange msg.epoch)) := by
      simp [States.recv,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch, hep_gt]
    rw [hrecv_eq]
    obtain ⟨_, hd2, hd3, _⟩ := epoch_gt_decide hep_gt
    simp only [hd2, hd3]
    sym_block 3
    have hpc_1a0 : (shiftAtomPl pl statesRecvAtom.id ekSentEntrySubAtom.id 0x118).atomAddr
        ekSentEntrySubAtom.id + 0x88#64 = pl.atomAddr statesRecvAtom.id + 0x1a0#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_1a0]
    refine reaches_refold_words63 rb.x1 8 136 264 392
      { c with b1 := { c.b1 with w4 := s.uc.epoch } } rfl rfl rfl (hk := ?_)
    rw [hc_eta]
    have hown := hself_rec (rb.x1 + 8#64) (add_ofNat_bound (by omega))
    refine Reaches.mono_pre (by sep_rw [hown, hlog_restore]; exact Entails.rfl) ?_
    exact exit_0x01a0_drop_ekSentCt1 deps rb (statesRecvStackNeed deps contracts)
      (physAvail - contracts.ekSentCt1PN s) (slotsAvail - contracts.ekSentCt1SlN s) physAvail slotsAvail
      rb.x0 rb.x1 msg.epoch s selfTail sp53 b1d0 b1e0 w200 b210 b390
      (by unfold EpilogueStageOwn; sep_cancel)
      hsp hsp_bound hstk hdrop_sn (Nat.sub_le _ _) (Nat.sub_le _ _)
      hout_al hout_bnd hself_bnd htail hb1d0 hb1e0 hb210 hb390 hcode hven1e4
  · -- `<` (`msg.epoch < s.uc.epoch`) -> `0x0ca0`
    have hrecv_eq : (States.ekSentCt1Received s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
        .ok { key := none, state := .ekSentCt1Received s } := by
      have hng : ¬ (msg.epoch > s.uc.epoch) := by
        rw [gt_iff_lt, BitVec.lt_def] at *; omega
      simp [States.recv,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch, hng, hep_lt]
    rw [hrecv_eq]
    obtain ⟨_, hd2, hd3, _⟩ := epoch_lt_decide hep_lt
    simp only [hd2, hd3]
    sym_block 3
    have hpc_ca0 : (shiftAtomPl pl statesRecvAtom.id ekSentEntrySubAtom.id 0x118).atomAddr
        ekSentEntrySubAtom.id + 0xb88#64 = pl.atomAddr statesRecvAtom.id + 0xca0#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_ca0]
    refine Reaches.mono_pre (by sep_rw [hlog_restore]; exact Entails.rfl) ?_
    exact ekSent_self_0x0ca0_ok deps rb (statesRecvStackNeed deps contracts)
      (physAvail - contracts.ekSentCt1PN s) (slotsAvail - contracts.ekSentCt1SlN s) physAvail slotsAvail
      rb.x0 rb.x1 s c Hself selfTail sp53 b1d0 b1e0 w200 b210 b390
      (by unfold EpilogueStageOwn; dsimp only [w63_s1, w63_s2, w63_s3, w8BytesB]; simp only [List.append_assoc]; sep_cancel)
      (by simp only [w63_s0, w8BytesB, List.append_assoc, hc_ep]) rfl rfl rfl
      hsp hsp_bound hstk hout_al hout_bnd hself_al hself_bnd htail
      (Nat.sub_le _ _) (Nat.sub_le _ _) hself_rec hb1d0 hb1e0 hb210 hb390 hcode hven2d5c
      (hpay_eq := by
        dsimp only [epiloguePayload504, epiloguePayload456, Words63.toBytes, Words8.toBytes]
        set_option linter.unusedSimpArgs false in
        simp only [word128_off16, word128_off16_rest,
          Carbon.word128OfBytesLE_leBytes64_append_leBytes64,
          leBytes128_append, leBytes128_append64_simp, BitVec.or_self,
          extract_append64_lo, extract_append64_hi, List.append_assoc, hc_ep])

end LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1
