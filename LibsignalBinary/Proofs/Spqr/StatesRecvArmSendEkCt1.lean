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
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux

/-!
# SPQR v1.6.0 `States::recv` `SendEk::Ct1Received` Arm (`StatesRecvArmSendEkCt1`)

Proves `arm_ct1Received_ok` (`tagWord = 5#64`, `0x0388`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCt1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  pure_sepConj_intro_left
  bupd_intro
)
open Carbon.Pure (leBytes128_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chunk Message MlKem spqrPolyApi spqrAuthApi States StatesResult
)
open LibsignalBinary.Proofs.Spqr.Defs (ChunkOwn extMaxLogLevelFilterSym MessageOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn StatesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf DecoderRecvWf LogFilterOff
  statesRecvJtAtom relocatable_chunkedEkSentCt1Own
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts
  ct1RecvRecvCt2ChunkSpec_frameX16 ct1RecvRecvCt2ChunkSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  sp_sub_add_bnd_al8 leBytes128_append64_simp
  epoch_trichotomy epoch_gt_decide epoch_lt_decide
  reaches_open_exists reaches_reloc_focus
  reaches_mat_uninit_focus reaches_split_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_symAddr_apply shiftAtomPl_veneer_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 FrameSavedOwn EpilogueStageOwn ValidRecvTagEntry prologue_dispatch_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms (
  ct1RecvEntrySubAtom ct1RecvEntrySubAtom_ok
  ct1RecvTagLogSubAtom ct1RecvTagLogSubAtom_ok
  ct1RecvCallSubAtom ct1RecvCallSubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (
  Words8 Words53 Words63 bs_words53 bs_words63
  Words53.toBytes_length Words63.toBytes_length
  sendEk_callee_stack_bounds epiloguePayload456 epiloguePayload504
  reaches_pure_in logVal_ls2_decide ofPanic_ok_of_not_isPanic
  reaches_msg_epoch reaches_msg_ct2 reaches_reloc_ct1Recv_words
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux (
  reaches_subAtom_in w8BytesB
  w63_s0 w63_s1 w63_s2 w63_s3
  ptsTo_words63_off
  extract_append64_lo extract_append64_hi reaches_refold_words63
  apply_exit_0x05d4 apply_finish_504_none reaches_statesRecv_post
  build_ct1Recv_state build_ekSentCt1_state
)

attribute [local simp]
  ct1RecvRecvCt2ChunkSpec_frameX16 ct1RecvRecvCt2ChunkSpec_frameX30
  Words53.toBytes_length Words63.toBytes_length

private theorem word128_off16 (w0 w1 w2 w3 : BitVec 64) :
    word128OfBytesLE (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3))) 16 =
      w3 ++ w2 := by
  have h : leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3)) =
      leBytes128 (w1 ++ w0) ++ (leBytes64 w2 ++ leBytes64 w3) := by
    rw [leBytes128_append64_simp, List.append_assoc]
  rw [h, Carbon.word128OfBytesLE_append_leBytes128_sixteen]
  exact Carbon.word128OfBytesLE_leBytes64_append_leBytes64 w2 w3

private theorem reaches_merge4_off {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (base : BitVec 64) (o0 o1 o2 o3 : Nat)
    {s0 s1 s2 s3 : List (BitVec 8)} (target : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hperm : Pall ⊢
      (ptsTo (base + BitVec.ofNat 64 o0) .full s0 ∗
       ptsTo (base + BitVec.ofNat 64 o1) .full s1 ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full s2 ∗
       ptsTo (base + BitVec.ofNat 64 o3) .full s3) ∗ rest)
    (heq : s0 ++ (s1 ++ (s2 ++ s3)) = target)
    (hk : Reaches onExit pc (ptsTo (base + BitVec.ofNat 64 o0) .full target ∗ rest) post)
    (hl0 : s0.length = 128 := by simp [leBytes128])
    (hl1 : s1.length = 128 := by simp [leBytes128])
    (hl2 : s2.length = 128 := by simp [leBytes128])
    (hl3 : s3.length = 120 := by simp [leBytes128])
    (ho1 : o0 + 128 = o1 := by decide) (ho2 : o1 + 128 = o2 := by decide)
    (ho3 : o2 + 128 = o3 := by decide) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  rw [StatesRecvArmHelpers.ptsTo_merge_off base o2 o3 s2 s3 (by omega) (by omega),
      StatesRecvArmHelpers.ptsTo_merge_off base o1 o2 s1 (s2 ++ s3) (by omega)
        (by simp [hl1, hl2, hl3]),
      StatesRecvArmHelpers.ptsTo_merge_off base o0 o1 s0 (s1 ++ (s2 ++ s3)) (by omega)
        (by simp [hl0, hl1, hl2, hl3]),
      heq]
  exact hk

private theorem ct1Recv_ct2_post_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr : BitVec 64)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) {a90Bs : List (BitVec 8)}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ChunkedEkSentCt1ReceivedOwn m.Block ((rb.sp - 0x10a0#64) + 928#64) .full s' ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1432#64) 376 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 504 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2312#64) 392 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full a90Bs ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 0x560 ∗
      FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hx25 : r.x25 = (rb.sp - 0x10a0#64) + 928#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16) (ha90 : a90Bs.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x131c#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.ok { key := none, state := .ekSentCt1Received s' }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have h3a0_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x3a0) (sz := 504)
    (by decide) (by decide) (by decide) (by decide)
  refine reaches_reloc_focus (ptr := spF + 928#64) (relocatable_chunkedEkSentCt1Own m.Block s')
    h3a0_al.1 (fun resBs Hres hres_len hres_rec => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  rcases bs_words63 hres_len with ⟨res63, rfl⟩
  have hr : r = { r with sp := spF, x19 := outPtr, x25 := spF + 928#64 } := by
    cases r; dsimp only at hrsp hx19 hx25 ⊢; subst hrsp hx19 hx25; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom ct1RecvCallSubAtom 0x1260 0xbc hcode rfl
    ct1RecvCallSubAtom_ok fun _ _ _ => ?_
  unfold EpilogueStageOwn
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsTo_words63_off spF 928 1056 1184 1312 res63 rfl rfl rfl)]
    exact Entails.rfl) ?_
  dsimp only [spF, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
  simp only [List.append_assoc]
  sym_block 46
  have hpc2ccc : (shiftAtomPl pl statesRecvAtom.id ct1RecvCallSubAtom.id 0x1260).atomAddr
      ct1RecvCallSubAtom.id + 0x1a6c#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc2ccc]
  refine reaches_refold_words63 spF 928 1056 1184 1312 res63 rfl rfl rfl (hk := ?_)
  have hstk0 : ptsTo spF .full (leBytes64 0#64 ++ sp53.toBytes) ⊢ |==> ptsToUninit spF 0x1b0 :=
    bupd_uninit_ptsTo spF (leBytes64 0#64 ++ sp53.toBytes) (by simp)
  refine reaches_bupd_focus hstk0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  have hstk_hi : (ptsTo (spF + 928#64) .full res63.toBytes ∗ ptsToUninit (spF + 1432#64) 376 ∗
      ptsToUninit (spF + 1808#64) 504 ∗ ptsToUninit (spF + 2312#64) 392 ∗
      ptsTo (spF + 2704#64) .full a90Bs ∗ ptsToUninit (spF + 2720#64) 0x560) ⊢
      |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
    have h1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 2720) (n1 := 16) (n2 := 0x560) (n := 0x570)
      (bupd_uninit_ptsTo _ a90Bs ha90) (bupd_intro _)
    have h2 := bupd_uninit_join_off spF (o1 := 2312) (o2 := 2704) (n1 := 392) (n2 := 0x570) (n := 1784)
      (bupd_intro _) h1
    have h3 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2312) (n1 := 504) (n2 := 1784) (n := 2288)
      (bupd_intro _) h2
    have h4 := bupd_uninit_join_off spF (o1 := 1432) (o2 := 1808) (n1 := 376) (n2 := 2288) (n := 2664)
      (bupd_intro _) h3
    exact bupd_uninit_join_off spF (o1 := 928) (o2 := 1432) (n1 := 504) (n2 := 2664) (n := 0xc60)
      (bupd_uninit_ptsTo _ res63.toBytes (by simp)) h4
  refine reaches_bupd_focus hstk_hi ?_ (hperm := by sep_frame; try exact Entails.rfl)
  exact apply_finish_504_none deps rb stackNeed
    physFloor slotsFloor paAfter saAfter
    outPtr selfPtr 6#64 (.ekSentCt1Received s') res63.toBytes Hres
    b1d0 b1e0 w200 b210
    (by unfold EpilogueStageOwn; sep_cancel)
    hsp hsp_bound hstk hout_al hout_bnd hpa hsa
    (by simp) hb1d0 hb1e0 hb210
    (build_ekSentCt1_state m.Block outPtr s' res63.toBytes Hres hout_bnd hres_rec)
    hcode hven2d5c

private theorem ct1Recv_ct2_call_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (physAvail slotsAvail : Nat)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (chunk : Chunk)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (selfBs : List (BitVec 8)) (Hself : SepProp)
    (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) {a90_0 a90_1 : BitVec 64}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗ Hself ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 928#64) 0x370 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 0x380 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full (leBytes64 a90_0 ++ leBytes64 a90_1) ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 0x560 ∗
      FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
      m.Heap physAvail slotsAvail ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts)
    (hct1_sn : contracts.ct1RecvSN ≤ statesRecvStackNeed deps contracts - 0x10a0)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hs'_ok : s.recv_ct2_chunk s.uc.epoch chunk = .ok s')
    (hpn : contracts.ct1RecvPN ≤ physAvail) (hsln : contracts.ct1RecvSlN ≤ slotsAvail)
    (hself_rec : ∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 →
      (ptsTo dst .full selfBs ∗ Hself) ⊢ ChunkedCt1ReceivedOwn m.Block dst .full s)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven1318 : pl.veneerAt statesRecvAtom.id 0x1318 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 1808#64 := by rfl)
    (hx23 : r.x23 = msgPtr := by rfl)
    (hx24 : r.x24 = s.uc.epoch := by rfl)
    (hx25 : r.x25 = (rb.sp - 0x10a0#64) + 928#64 := by rfl)
    (hpay_eq : epiloguePayload504 r w1b0 w1b8 w1c0 w1c8
        (leBytes64 a90_0 ++ leBytes64 a90_1) = selfBs) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1260#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - contracts.ct1RecvPN ≤ pa ∧ slotsAvail - contracts.ct1RecvSlN ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.ok { key := none, state := .ekSentCt1Received s' }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗
          (ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗ postRest))) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have hr : r =
      { r with
        sp := spF, x19 := outPtr, x22 := spF + 1808#64,
        x23 := msgPtr, x24 := s.uc.epoch, x25 := spF + 928#64 } := by
    cases r; dsimp only at hrsp hx19 hx22 hx23 hx24 hx25 ⊢
    subst hrsp hx19 hx22 hx23 hx24 hx25; rfl
  rw [hr]
  refine reaches_split_uninit_focus (spF + 928#64) 504 376 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (spF + 1808#64) 504 392 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  have h1432 : (spF + 928#64) + 504#64 = spF + 1432#64 := by rw [BitVec.add_assoc]; rfl
  have h2312 : (spF + 1808#64) + 504#64 = spF + 2312#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1432, h2312]
  refine reaches_mat_uninit_focus (spF + 1808#64) 504 (fun stgBs hstg => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  rcases bs_words63 hstg with ⟨stg63, rfl⟩
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsTo_words63_off spF 1808 1936 2064 2192 stg63 rfl rfl rfl)]
    exact Entails.rfl) ?_
  dsimp only [spF, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
  simp only [List.append_assoc]
  refine reaches_subAtom_in statesRecvAtom ct1RecvCallSubAtom 0x1260 0 hcode rfl
    ct1RecvCallSubAtom_ok fun _ _ liftAtom2 => ?_
  have hven1318Sub : (shiftAtomPl pl statesRecvAtom.id ct1RecvCallSubAtom.id 0x1260).veneerAt
      ct1RecvCallSubAtom.id 0xb8 = none := shiftAtomPl_veneer_none rfl hven1318
  have h3a0_bnd : ((rb.sp - 0x10a0#64) + 928#64).toNat + 504 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x3a0) (sz := 504)
      (by decide) (by decide) (by decide) (by decide)).1
  have h3a0_m8 : ((rb.sp - 0x10a0#64) + 928#64).toNat % 8 = 0 :=
    (sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x3a0) (sz := 504)
      (by decide) (by decide) (by decide) (by decide)).2
  have h710_bnd : ((rb.sp - 0x10a0#64) + 1808#64).toNat + 504 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x710) (sz := 504)
      (by decide) (by decide) (by decide) (by decide)).1
  have h710_m8 : ((rb.sp - 0x10a0#64) + 1808#64).toNat % 8 = 0 :=
    (sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x710) (sz := 504)
      (by decide) (by decide) (by decide) (by decide)).2
  have hchunk_bnd : (msgPtr + 10#64).toNat + 34 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  unfold EpilogueStageOwn
  sym_block 46
  refine reaches_merge4_off (rb.sp - 0x10a0#64) 1808 1936 2064 2192 selfBs
    (by sep_frame; try exact Entails.rfl)
    (by
      rw [← hpay_eq]
      dsimp only [epiloguePayload504, epiloguePayload456, leBytes128]
      simp only [extract_append64_lo, extract_append64_hi, List.append_assoc]) ?_
  have h710_own := hself_rec ((rb.sp - 0x10a0#64) + 1808#64) h710_bnd
  unfold FrameSavedOwn
  refine Reaches.mono_pre (by sep_rw [h710_own]; exact Entails.rfl) ?_
  sym_call (liftAtom2 (contracts.ct1_recv_ok ((rb.sp - 0x10a0#64) + 928#64)
    ((rb.sp - 0x10a0#64) + 1808#64) (msgPtr + 10#64)
    dqMsg s s.uc.epoch chunk s' physAvail slotsAvail) (by decide))
  have hpc131c : (shiftAtomPl pl statesRecvAtom.id ct1RecvCallSubAtom.id 0x1260).atomAddr
      ct1RecvCallSubAtom.id + 0xbc#64 = pl.atomAddr statesRecvAtom.id + 0x131c#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc131c]
  refine reaches_open_exists (fun paAfter => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun saAfter => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in
    (physAvail - contracts.ct1RecvPN ≤ paAfter ∧
      slotsAvail - contracts.ct1RecvSlN ≤ saAfter ∧
      DecoderRecvWf s'.receiving_ct2)
    fun ⟨hpa, hsa, _⟩ => ?_
  have ha90Len : (leBytes64 a90_0 ++ leBytes64 a90_1).length = 16 := rfl
  exact ct1Recv_ct2_post_ok deps rb (statesRecvStackNeed deps contracts)
    (physAvail - contracts.ct1RecvPN) (slotsAvail - contracts.ct1RecvSlN) paAfter saAfter
    outPtr selfPtr s' sp53 b1d0 b1e0 w200 b210 b390
    (by unfold EpilogueStageOwn FrameSavedOwn; sep_cancel)
    hsp hsp_bound hstk
    rfl rfl rfl
    hout_al hout_bnd hpa hsa hb1d0 hb1e0 hb210 hb390 ha90Len hcode hven2d5c

theorem arm_ct1Received_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ct1Received s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Received s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct1Received s))
        (statesRecvSlotsNeed deps contracts (.ct1Received s))
        (statesRecvStackNeed deps contracts)) := by
  have hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hven5e8 := hpl.ven_states_recv 0x5e8 (by decide)
  have hven1318 := hpl.ven_states_recv 0x1318 (by decide)
  have hven2d5c := hpl.ven_states_recv 0x2d5c (by decide)
  obtain ⟨hstk, _, hdrop_sn, _, _, _, hct1_sn, _⟩ := sendEk_callee_stack_bounds deps contracts
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed]
  refine reaches_statesRecv_post ?_
  refine reaches_pure_in
    (rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      !((States.ct1Received s : States spqrPolyApi (spqrAuthApi F)).recv K msg).isPanic ∧
      contracts.ct1RecvPN ≤ physAvail ∧ contracts.ct1RecvSlN ≤ slotsAvail)
    fun ⟨hx0, hx1, hx2, _, hout_al, hout_bnd, _, hself_al, hself_bnd,
      _, hmsg_al, hmsg_bnd, hno_panic, hpn, hsln⟩ => ?_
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
  refine reaches_reloc_ct1Recv_words m.Block rb.x1 s hself_bnd fun c Hself hc_ep hself_rec => ?_
  have hc_eta : ({ c with w6 := s.uc.epoch } : Words63) = c := by
    cases c; dsimp only at hc_ep ⊢; subst hc_ep; rfl
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (prologue_dispatch_ok rb (statesRecvStackNeed deps contracts) 5#64 0x0388#64
      hsp hstk hself_bnd hself_al hcode hjt (by unfold ValidRecvTagEntry; simp)
      fun w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bound => ?_)
  rcases bs_words53 hsp424 with ⟨sp53, rfl⟩
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have ha90_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0xa90) (sz := 16)
    (by decide) (by decide) (by decide) (by decide)
  refine reaches_split_uninit_focus (spF + 0xa90#64) 16 0x560 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_mat_uninit_focus (spF + 2704#64) 16 (fun a90Bs ha90 => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_msg_epoch rb.x2 dqMsg msg fun Hmsg hmsg_restore => ?_
  refine reaches_subAtom_in statesRecvAtom ct1RecvEntrySubAtom 0x388 0 hcode rfl
    ct1RecvEntrySubAtom_ok fun _ _ _ => ?_
  unfold EpilogueStageOwn
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsTo_words63_off rb.x1 8 136 264 392 c rfl rfl rfl)]
    exact Entails.rfl) ?_
  dsimp only [spF, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
  simp only [List.append_assoc]
  sym_block 35
  refine Reaches.mono_pre (by sep_rw [hmsg_restore]; exact Entails.rfl) ?_
  rw [hc_ep]
  rcases epoch_trichotomy msg.epoch s.uc.epoch with hep_eq | hep_gt | hep_lt
  · -- `=` (`msg.epoch = s.uc.epoch`)
    rw [hep_eq]
    have hle_refl : decide (s.uc.epoch ≤ s.uc.epoch) = true := decide_eq_true (BitVec.le_refl _)
    simp only [hle_refl, ↓reduceIte]
    sym_block 1
    have hpc1150 : (shiftAtomPl pl statesRecvAtom.id ct1RecvEntrySubAtom.id 0x388).atomAddr
        ct1RecvEntrySubAtom.id + 0xdc8#64 = pl.atomAddr statesRecvAtom.id + 0x1150#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc1150]
    refine reaches_msg_ct2 rb.x2 dqMsg msg (fun chunk Hmsg_rest hp_ct2 hmsg_rec2 => ?_)
      (fun tag Hmsg_rest hb6 hnot_ct2 hmsg_rec2 => ?_)
    · -- `.ct2 chunk` -> `ct1Recv_ct2_call_ok` at `0x1260`
      have hrecv_eq : (States.ct1Received s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
          (do let s' ← StatesResult.ofPanic (s.recv_ct2_chunk msg.epoch chunk)
              .ok { key := none, state := .ekSentCt1Received s' }) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch,
          hep_eq, hp_ct2]
      rw [hrecv_eq] at hno_panic ⊢
      have hnp : !(StatesResult.ofPanic (s.recv_ct2_chunk msg.epoch chunk)).isPanic = true := by
        cases h : StatesResult.ofPanic (s.recv_ct2_chunk msg.epoch chunk) with
        | ok _ => rfl
        | error e => cases e <;> simp [h, Bind.bind, Except.bind, StatesResult.isPanic,
            CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hno_panic ⊢
      obtain ⟨s', hs'_ok⟩ := ofPanic_ok_of_not_isPanic hnp
      simp only [hs'_ok, StatesResult.ofPanic, Bind.bind, Except.bind]
      rw [hep_eq] at hs'_ok
      refine reaches_refold_words63 rb.x1 8 136 264 392 { c with w6 := s.uc.epoch } rfl rfl rfl
        (hk := ?_)
      rw [hc_eta]
      have hself_free : (ptsToU64 rb.x1 .full 5#64 ∗ ptsTo (rb.x1 + 8#64) .full c.toBytes ∗
          ptsTo (rb.x1 + 512#64) .full selfTail) ⊢ |==> ptsToUninit rb.x1 0x3a0 := by
        have h2 := bupd_uninit_join_off rb.x1 (o1 := 8) (o2 := 512) (n1 := 504) (n2 := 416) (n := 920)
          (bupd_uninit_ptsTo _ c.toBytes (by simp)) (bupd_uninit_ptsTo _ selfTail htail)
        exact bupd_uninit_join_zero rb.x1 (n1 := 8) (n2 := 920) (n := 0x3a0) (bupd_uninit_u64 _ _) h2
      refine reaches_bupd_focus hself_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
      refine reaches_subAtom_in statesRecvAtom ct1RecvTagLogSubAtom 0x1150 0 hcode rfl
        ct1RecvTagLogSubAtom_ok fun _ _ _ => ?_
      rw [← shiftAtomPl_symAddr_apply pl statesRecvAtom.id ct1RecvTagLogSubAtom.id 0x1150 extMaxLogLevelFilterSym]
      sym_block 6
      sym_branch hbr
      · rw [shiftAtomPl_symAddr_apply]
        have hpc1260 : (shiftAtomPl pl statesRecvAtom.id ct1RecvTagLogSubAtom.id 0x1150).atomAddr
            ct1RecvTagLogSubAtom.id + 0x110#64 = pl.atomAddr statesRecvAtom.id + 0x1260#64 := by
          rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
        rw [hpc1260]
        refine Reaches.mono_pre (by sep_rw [hlog_restore]; exact Entails.rfl) ?_
        refine Reaches.mono_post ?_
          (ct1Recv_ct2_call_ok deps contracts rb physAvail slotsAvail
            rb.x0 rb.x1 rb.x2 dqMsg s chunk s' c.toBytes Hself sp53 b1d0 b1e0 w200 b210 b390
            (postRest := ptsToU64 rb.x2 dqMsg msg.epoch ∗
              Carbon.ptsToU8 (rb.x2 + 8#64) dqMsg 6#8 ∗ Hmsg_rest ∗ LogFilterOff pl dqLog logVal)
            (by unfold EpilogueStageOwn; sep_cancel)
            hsp hsp_bound hstk hct1_sn hout_al hout_bnd hmsg_bnd hs'_ok hpn hsln hself_rec
            hb1d0 hb1e0 hb210 hb390 hcode hven1318 hven2d5c
            (hpay_eq := by
              dsimp only [epiloguePayload504, epiloguePayload456, Words63.toBytes, Words8.toBytes]
              set_option linter.unusedSimpArgs false in
              simp only [word128_off16, leBytes128_append, leBytes128_append64_simp,
                extract_append64_lo, extract_append64_hi, List.append_assoc, hc_ep]))
        intro _
        exact Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ =>
          Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _
            (Carbon.sepExists_mono fun _ => Carbon.sepExists_mono fun _ =>
              Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _
                (Carbon.sepConj_mono_right _ (by sep_rw [hmsg_rec2]; exact Entails.rfl))))))))
      · obtain ⟨hd_le, _⟩ := logVal_ls2_decide hlog_le
        exfalso; rw [hd_le] at hbr; cases hbr
    · -- non-`.ct2` -> `0x13d4..0x13e8 -> 0x2ccc`
      have hrecv_eq : (States.ct1Received s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
          .ok { key := none, state := .ct1Received s } := by
        cases hpay : msg.payload with
        | ct2 c => exact False.elim (hnot_ct2 c hpay)
        | _ => simp [States.recv,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch, hep_eq, hpay]
      rw [hrecv_eq]
      refine reaches_subAtom_in statesRecvAtom ct1RecvTagLogSubAtom 0x1150 0 hcode rfl
        ct1RecvTagLogSubAtom_ok fun _ _ _ => ?_
      sym_block 2
      sym_branch hbr
      · have hpc13d4 : (shiftAtomPl pl statesRecvAtom.id ct1RecvTagLogSubAtom.id 0x1150).atomAddr
            ct1RecvTagLogSubAtom.id + 0x284#64 = pl.atomAddr statesRecvAtom.id + 0x13d4#64 := by
          rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
        rw [hpc13d4]
        refine reaches_subAtom_in statesRecvAtom ct1RecvCallSubAtom 0x1260 0x174 hcode rfl
          ct1RecvCallSubAtom_ok fun _ _ _ => ?_
        sym_block 6
        have hpc2ccc : (shiftAtomPl pl statesRecvAtom.id ct1RecvCallSubAtom.id 0x1260).atomAddr
            ct1RecvCallSubAtom.id + 0x1a6c#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
          rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
        rw [hpc2ccc]
        refine reaches_refold_words63 rb.x1 8 136 264 392 { c with w6 := s.uc.epoch } rfl rfl rfl
          (hk := ?_)
        rw [hc_eta]
        have hself_free : (ptsToU64 rb.x1 .full 5#64 ∗ ptsTo (rb.x1 + 8#64) .full c.toBytes ∗
            ptsTo (rb.x1 + 512#64) .full selfTail) ⊢ |==> ptsToUninit rb.x1 0x3a0 := by
          have h2 := bupd_uninit_join_off rb.x1 (o1 := 8) (o2 := 512) (n1 := 504) (n2 := 416) (n := 920)
            (bupd_uninit_ptsTo _ c.toBytes (by simp)) (bupd_uninit_ptsTo _ selfTail htail)
          exact bupd_uninit_join_zero rb.x1 (n1 := 8) (n2 := 920) (n := 0x3a0) (bupd_uninit_u64 _ _) h2
        refine reaches_bupd_focus hself_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
        have hstk0 : ptsTo spF .full (leBytes64 0#64 ++ sp53.toBytes) ⊢ |==> ptsToUninit spF 0x1b0 :=
          bupd_uninit_ptsTo spF (leBytes64 0#64 ++ sp53.toBytes) (by simp)
        refine reaches_bupd_focus hstk0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
        have ha90_free : ptsTo (spF + 2704#64) .full (leBytes64 c.w4 ++ leBytes64 c.w5) ⊢
            |==> ptsToUninit (spF + 2704#64) 16 :=
          bupd_uninit_ptsTo (spF + 2704#64) _ (by simp)
        refine reaches_bupd_focus ha90_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
        have hstk_hi : (ptsToUninit (spF + 928#64) 0x370 ∗ ptsToUninit (spF + 1808#64) 0x380 ∗
            ptsToUninit (spF + 2704#64) 16 ∗ ptsToUninit (spF + 2720#64) 0x560) ⊢
            |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
          have h1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 2720) (n1 := 16) (n2 := 0x560) (n := 0x570)
            (bupd_intro _) (bupd_intro _)
          have h2 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2704) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
            (bupd_intro _) h1
          exact bupd_uninit_join_off spF (o1 := 928) (o2 := 1808) (n1 := 0x370) (n2 := 0x8f0) (n := 0xc60)
            (bupd_intro _) h2
        refine reaches_bupd_focus hstk_hi ?_ (hperm := by sep_frame; try exact Entails.rfl)
        refine Reaches.mono_pre (by sep_rw [hmsg_rec2, hlog_restore]; exact Entails.rfl) ?_
        exact apply_finish_504_none deps rb (statesRecvStackNeed deps contracts)
          (physAvail - contracts.ct1RecvPN) (slotsAvail - contracts.ct1RecvSlN) physAvail slotsAvail
          rb.x0 rb.x1 5#64 (.ct1Received s) c.toBytes Hself
          b1d0 b1e0 w200 b210
          (by unfold EpilogueStageOwn; sep_cancel)
          hsp hsp_bound hstk hout_al hout_bnd (Nat.sub_le _ _) (Nat.sub_le _ _)
          (by simp) hb1d0 hb1e0 hb210
          (build_ct1Recv_state m.Block rb.x0 s c.toBytes Hself hout_bnd hself_rec)
          hcode hven2d5c
          (hpay_eq := by
            dsimp only [epiloguePayload504, epiloguePayload456, Words63.toBytes, Words8.toBytes]
            set_option linter.unusedSimpArgs false in
            simp only [word128_off16, leBytes128_append, leBytes128_append64_simp,
              extract_append64_lo, extract_append64_hi, List.append_assoc, hc_ep])
      · exfalso
        simp only [bne_eq_false_iff_eq] at hbr
        have hlt8 := tag.isLt
        have htag : tag.toNat = 6 := by
          have := congrArg BitVec.toNat hbr
          simp at this; omega
        have hbv : tag = 6#8 := BitVec.eq_of_toNat_eq htag
        rw [hbv] at hb6; cases hb6
  · -- `>` (`s.uc.epoch < msg.epoch`) -> `0x05d4`
    have hrecv_eq : (States.ct1Received s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
        .error (.err (.epochOutOfRange msg.epoch)) := by
      simp [States.recv,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch, hep_gt]
    rw [hrecv_eq]
    obtain ⟨hd1, hd2, hd3, hd4⟩ := epoch_gt_decide hep_gt
    simp only [hd2, hd3]
    sym_block 3
    have hpc5d4 : (shiftAtomPl pl statesRecvAtom.id ct1RecvEntrySubAtom.id 0x388).atomAddr
        ct1RecvEntrySubAtom.id + 0x24c#64 = pl.atomAddr statesRecvAtom.id + 0x5d4#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc5d4]
    refine reaches_refold_words63 rb.x1 8 136 264 392 { c with w6 := s.uc.epoch } rfl rfl rfl
      (hk := ?_)
    rw [hc_eta]
    have hown := hself_rec (rb.x1 + 8#64) (add_ofNat_bound (by omega))
    refine Reaches.mono_pre (by sep_rw [hown, hlog_restore]; exact Entails.rfl) ?_
    exact apply_exit_0x05d4 deps rb (statesRecvStackNeed deps contracts)
      (physAvail - contracts.ct1RecvPN) (slotsAvail - contracts.ct1RecvSlN) physAvail slotsAvail
      rb.x0 rb.x1 5#64 msg.epoch s selfTail sp53 b1d0 b1e0 w200 b210 b390
      (by unfold EpilogueStageOwn; sep_cancel)
      hsp hsp_bound hstk hdrop_sn (Nat.sub_le _ _) (Nat.sub_le _ _)
      hout_al hout_bnd hself_bnd htail hb1d0 hb1e0 hb210 hb390 hcode hven5e8
  · -- `<` (`msg.epoch < s.uc.epoch`) -> `0x13d4`
    have hrecv_eq : (States.ct1Received s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
        .ok { key := none, state := .ct1Received s } := by
      have hng : ¬ (msg.epoch > s.uc.epoch) := by
        rw [gt_iff_lt, BitVec.lt_def] at *; omega
      simp [States.recv,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch, hng, hep_lt]
    rw [hrecv_eq]
    obtain ⟨hd1, hd2, hd3, hd4⟩ := epoch_lt_decide hep_lt
    simp only [hd2, hd3]
    sym_block 4
    have hpc13d4 : (shiftAtomPl pl statesRecvAtom.id ct1RecvEntrySubAtom.id 0x388).atomAddr
        ct1RecvEntrySubAtom.id + 0x104c#64 = pl.atomAddr statesRecvAtom.id + 0x13d4#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc13d4]
    refine reaches_subAtom_in statesRecvAtom ct1RecvCallSubAtom 0x1260 0x174 hcode rfl
      ct1RecvCallSubAtom_ok fun _ _ _ => ?_
    sym_block 6
    have hpc2ccc : (shiftAtomPl pl statesRecvAtom.id ct1RecvCallSubAtom.id 0x1260).atomAddr
        ct1RecvCallSubAtom.id + 0x1a6c#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc2ccc]
    refine reaches_refold_words63 rb.x1 8 136 264 392 { c with w6 := s.uc.epoch } rfl rfl rfl
      (hk := ?_)
    rw [hc_eta]
    have hself_free : (ptsToU64 rb.x1 .full 5#64 ∗ ptsTo (rb.x1 + 8#64) .full c.toBytes ∗
        ptsTo (rb.x1 + 512#64) .full selfTail) ⊢ |==> ptsToUninit rb.x1 0x3a0 := by
      have h2 := bupd_uninit_join_off rb.x1 (o1 := 8) (o2 := 512) (n1 := 504) (n2 := 416) (n := 920)
        (bupd_uninit_ptsTo _ c.toBytes (by simp)) (bupd_uninit_ptsTo _ selfTail htail)
      exact bupd_uninit_join_zero rb.x1 (n1 := 8) (n2 := 920) (n := 0x3a0) (bupd_uninit_u64 _ _) h2
    refine reaches_bupd_focus hself_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have hstk0 : ptsTo spF .full (leBytes64 0#64 ++ sp53.toBytes) ⊢ |==> ptsToUninit spF 0x1b0 :=
      bupd_uninit_ptsTo spF (leBytes64 0#64 ++ sp53.toBytes) (by simp)
    refine reaches_bupd_focus hstk0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have ha90_free : ptsTo (spF + 2704#64) .full (leBytes64 c.w4 ++ leBytes64 c.w5) ⊢
        |==> ptsToUninit (spF + 2704#64) 16 :=
      bupd_uninit_ptsTo (spF + 2704#64) _ (by simp)
    refine reaches_bupd_focus ha90_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have hstk_hi : (ptsToUninit (spF + 928#64) 0x370 ∗ ptsToUninit (spF + 1808#64) 0x380 ∗
        ptsToUninit (spF + 2704#64) 16 ∗ ptsToUninit (spF + 2720#64) 0x560) ⊢
        |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
      have h1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 2720) (n1 := 16) (n2 := 0x560) (n := 0x570)
        (bupd_intro _) (bupd_intro _)
      have h2 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2704) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
        (bupd_intro _) h1
      exact bupd_uninit_join_off spF (o1 := 928) (o2 := 1808) (n1 := 0x370) (n2 := 0x8f0) (n := 0xc60)
        (bupd_intro _) h2
    refine reaches_bupd_focus hstk_hi ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine Reaches.mono_pre (by sep_rw [hlog_restore]; exact Entails.rfl) ?_
    exact apply_finish_504_none deps rb (statesRecvStackNeed deps contracts)
      (physAvail - contracts.ct1RecvPN) (slotsAvail - contracts.ct1RecvSlN) physAvail slotsAvail
      rb.x0 rb.x1 5#64 (.ct1Received s) c.toBytes Hself
      b1d0 b1e0 w200 b210
      (by unfold EpilogueStageOwn; sep_cancel)
      hsp hsp_bound hstk hout_al hout_bnd (Nat.sub_le _ _) (Nat.sub_le _ _)
      (by simp) hb1d0 hb1e0 hb210
      (build_ct1Recv_state m.Block rb.x0 s c.toBytes Hself hout_bnd hself_rec)
      hcode hven2d5c
      (hpay_eq := by
        dsimp only [epiloguePayload504, epiloguePayload456, Words63.toBytes, Words8.toBytes]
        set_option linter.unusedSimpArgs false in
        simp only [word128_off16, leBytes128_append, leBytes128_append64_simp,
          extract_append64_lo, extract_append64_hi, List.append_assoc, hc_ep])

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCt1
