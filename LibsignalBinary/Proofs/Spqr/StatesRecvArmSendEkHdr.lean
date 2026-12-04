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
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkHdrAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkHdrExit

/-!
# SPQR v1.6.0 `States::recv` `SendEk::HeaderSent` Arm (`StatesRecvArmSendEkHdr`)

Proves `arm_headerSent_ok` (`tagWord = 4#64`, `0x02ac`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkHdr

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_mono_right sepExists_intro sepExists_mono pure_sepConj_intro_left bupd_intro
)
open Carbon.Pure (leBytes128_append leBytes128_eq_append_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chunk Message MlKem spqrPolyApi spqrAuthApi States StatesResult
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (HeaderSentRecvChunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  ChunkOwn extMaxLogLevelFilterSym MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn StatesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf DecoderRecvWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts HeaderSentRecvCt1OutOwn
  headerSentRecvCt1ChunkSpec_frameX16 headerSentRecvCt1ChunkSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  sp_sub_add_bnd_al8 memcpy_pure leBytes128_append64_simp ptsTo_merge_off
  epoch_trichotomy epoch_gt_decide epoch_lt_decide
  reaches_open_exists reaches_mat_uninit_focus reaches_split_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_veneer_none shiftAtomPl_atomAddr_self shiftAtomPl_symAddr_apply
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 FrameSavedOwn EpilogueStageOwn ValidRecvTagEntry prologue_dispatch_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms (
  hdrSentEntrySubAtom hdrSentEntrySubAtom_ok
  hdrSentEqPreSubAtom hdrSentEqPreSubAtom_ok
  hdrSentEqPostSubAtom hdrSentEqPostSubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2 (
  ekSentAd0SubAtom ekSentAd0SubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (
  Words8 Words53 Words63 bs_words2 bs_words53
  Words53.toBytes_length Words63.toBytes_length
  sendEk_callee_stack_bounds
  epiloguePayload456 epiloguePayload504 epiloguePayload880
  reaches_pure_in logVal_ls2_decide ofPanic_ok_of_not_isPanic
  reaches_msg_epoch reaches_msg_ct1 reaches_reloc_ct1Recv_words reaches_merge_ptsTo_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux (
  reaches_subAtom_in w8BytesB w8BytesB_length
  w63_s0 w63_s1 w63_s2 w63_s3 ptsTo_words63_off
  extract_append64_lo extract_append64_hi reaches_refold_words63
  sp53_s0 sp53_s1 sp53_s2 ptsTo_sp53_split reaches_reclaim_sp53
  apply_finish_504_none build_ct1Recv_state reaches_statesRecv_post
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkHdrAux (
  word128_off16 reaches_reloc_hdrSent_at hdrSent_still_post_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkHdrExit (
  hdrSent_gt_tailcall_ok hdrSent_copy376_lt_ok hdrSent_copy376_badtag_ok
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  headerSentRecvCt1ChunkSpec_frameX16 headerSentRecvCt1ChunkSpec_frameX30
  Words53.toBytes_length Words63.toBytes_length w8BytesB_length

attribute [local irreducible]
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn StatesRecvResultOwn ChunkOwn MessageOwn

private theorem reaches_join_off {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (base : BitVec 64) (o1 o2 : Nat) {b1 b2 : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) ∗ rest) post)
    (hperm : Pall ⊢ ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full b2 ∗ rest := by sep_frame; try exact Entails.rfl)
    (ho : o1 + b1.length = o2 := by simp) (h64 : b1.length + b2.length ≤ 2 ^ 64 := by simp) :
    Reaches onExit pc Pall post :=
  reaches_merge_ptsTo_off base o1 o2 b1 b2 ho h64 hk hperm

set_option maxHeartbeats 550000 in
private theorem hdrSent_done_post_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr : BitVec 64) (dqLog : Dfrac) (logVal : BitVec 64)
    (ct1r : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (tail368 : List (BitVec 8)) {s0 s1 s2 : List (BitVec 8)}
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ptsToU64 ((rb.sp - 0x10a0#64) + 928#64) .full 2#64 ∗
      ChunkedCt1ReceivedOwn m.Block ((rb.sp - 0x10a0#64) + 936#64) .full ct1r ∗
      ptsTo ((rb.sp - 0x10a0#64) + 1440#64) .full tail368 ∗
      ptsTo (rb.sp - 0x10a0#64) .full s0 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 160#64) .full s1 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 320#64) .full s2 ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 880 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2688#64) 16 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2704#64) 0x570 ∗
      ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
      FrameSavedOwn rb stackNeed ∗ m.Heap paAfter saAfter ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter)
    (ht368 : tail368.length = 368) (hlog_le : logVal.toNat ≤ 1)
    (hs0 : s0.length = 160) (hs1 : s1.length = 160) (hs2 : s2.length = 112)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hx20 : r.x20 = (rb.sp - 0x10a0#64) + 1192#64 := by rfl)
    (hx21 : r.x21 = (rb.sp - 0x10a0#64) + 928#64 := by rfl)
    (hx25 : r.x25 = (rb.sp - 0x10a0#64) + 928#64 := by rfl) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x0fa8#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := .ct1Received ct1r }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗
          (LogFilterOff pl dqLog logVal ∗ postRest))) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  rcases bs_words2 hb390 with ⟨b390_0, b390_1, rfl⟩
  have hlog_restore : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
      LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
  have h3a0_928_bnd : (spF + 928#64).toNat + 0x3a0 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x3a0) (sz := 0x3a0)
      (by decide) (by decide) (by decide) (by decide)).1
  have h936_eq : spF + 936#64 = (spF + 928#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [h936_eq]
  refine reaches_reloc_ct1Recv_words m.Block (spF + 928#64) ct1r h3a0_928_bnd fun d Hd _ hd_rec => ?_
  rw [← h936_eq]
  refine reaches_split_uninit_focus (spF + 2704#64) 1104 288 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  have h3808 : (spF + 2704#64) + 1104#64 = spF + 3808#64 := by rw [BitVec.add_assoc]; rfl
  rw [h3808]
  refine reaches_split_uninit_focus (spF + 3808#64) 16 272 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  have h3824 : (spF + 3808#64) + 16#64 = spF + 3824#64 := by rw [BitVec.add_assoc]; rfl
  rw [h3824]
  refine reaches_mat_uninit_focus (spF + 3808#64) 16 (fun ee0Bs hee0 => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  rcases bs_words2 hee0 with ⟨ee0_0, ee0_1, rfl⟩
  have hr : r = { r with
      sp := spF, x19 := outPtr, x20 := spF + 1192#64, x21 := spF + 928#64, x25 := spF + 928#64 } := by
    cases r; dsimp only at hrsp hx19 hx20 hx21 hx25 ⊢; subst hrsp hx19 hx20 hx21 hx25; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom hdrSentEqPreSubAtom 0xf68 0x40 hcode rfl
    hdrSentEqPreSubAtom_ok fun _ _ _ => ?_
  unfold EpilogueStageOwn
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsTo_words63_off spF 936 1064 1192 1320 d rfl rfl rfl)]
    exact Entails.rfl) ?_
  rw [← shiftAtomPl_symAddr_apply pl statesRecvAtom.id hdrSentEqPreSubAtom.id 0xf68 extMaxLogLevelFilterSym]
  let bg0 : SepProp :=
    ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
    ptsToU64 (spF + 928#64) .full 2#64 ∗ Hd ∗ ptsTo (spF + 1440#64) .full tail368 ∗
    ptsTo spF .full s0 ∗ ptsTo (spF + 160#64) .full s1 ∗ ptsTo (spF + 320#64) .full s2 ∗
    ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
    ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
    ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗
    ptsToUninit (spF + 1808#64) 880 ∗ ptsToUninit (spF + 2688#64) 16 ∗
    ptsToUninit (spF + 2704#64) 1104 ∗ ptsToUninit (spF + 3824#64) 272 ∗
    FrameSavedOwn rb stackNeed ∗ m.Heap paAfter saAfter ∗ postRest
  refine Reaches.mono_pre (by
    dsimp only [bg0]
    sep_perm : _ ⊢
      CodeAtomLoaded hdrSentEqPreSubAtom (shiftAtomPl pl statesRecvAtom.id hdrSentEqPreSubAtom.id 0xf68) ∗
      regsOwn { r with sp := spF, x19 := outPtr, x20 := spF + 1192#64, x21 := spF + 928#64, x25 := spF + 928#64 } ∗
      ptsTo (spF + 936#64) .full (w63_s0 d) ∗ ptsTo (spF + 1064#64) .full (w63_s1 d) ∗
      ptsTo (spF + 1192#64) .full (w63_s2 d) ∗ ptsTo (spF + 1320#64) .full (w63_s3 d) ∗
      ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
      ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
      ptsTo (spF + 3808#64) .full (leBytes64 ee0_0 ++ leBytes64 ee0_1) ∗
      ptsTo (spF + 0x390#64) .full (leBytes64 b390_0 ++ leBytes64 b390_1) ∗
      ptsToU64 ((shiftAtomPl pl statesRecvAtom.id hdrSentEqPreSubAtom.id 0xf68).symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
      ctx ∗ bg0) ?_
  generalize hbg : bg0 = restBg
  dsimp only [spF, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
  simp only [List.append_assoc]
  sym_block 39
  sym_branch hbr
  · rw [shiftAtomPl_symAddr_apply]
    have hpc113c : (shiftAtomPl pl statesRecvAtom.id hdrSentEqPreSubAtom.id 0xf68).atomAddr
        hdrSentEqPreSubAtom.id + 0x1d4#64 = pl.atomAddr statesRecvAtom.id + 0x113c#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc113c]
    refine reaches_subAtom_in statesRecvAtom hdrSentEqPostSubAtom 0x113c 0 hcode rfl
      hdrSentEqPostSubAtom_ok fun _ _ _ => ?_
    sym_block 5
    have hpcAd0 : (shiftAtomPl pl statesRecvAtom.id hdrSentEqPostSubAtom.id 0x113c).atomAddr
        hdrSentEqPostSubAtom.id - 1644#64 = pl.atomAddr statesRecvAtom.id + 0x0ad0#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [hpcAd0]
    refine reaches_subAtom_in statesRecvAtom ekSentAd0SubAtom 0x0ad0 0 hcode rfl
      ekSentAd0SubAtom_ok fun _ _ _ => ?_
    sym_block 2
    subst hbg; dsimp only [bg0, spF]
    have hpc2ccc : (shiftAtomPl pl statesRecvAtom.id ekSentAd0SubAtom.id 0x0ad0).atomAddr
        ekSentAd0SubAtom.id + 0x21fc#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc2ccc]
    refine reaches_refold_words63 spF 936 1064 1192 1320 d rfl rfl rfl (hk := ?_)
    refine reaches_reclaim_sp53 spF (h0 := hs0) (h1 := hs1) (h2 := hs2) (hk := ?_)
    have hstk_hi : (ptsToU64 (spF + 928#64) .full 2#64 ∗ ptsTo (spF + 936#64) .full d.toBytes ∗
        ptsTo (spF + 1440#64) .full tail368 ∗ ptsToUninit (spF + 1808#64) 880 ∗
        ptsToUninit (spF + 2688#64) 16 ∗ ptsToUninit (spF + 2704#64) 1104 ∗
        ptsTo (spF + 3808#64) .full (leBytes128 (d.w5 ++ d.w4)) ∗
        ptsToUninit (spF + 3824#64) 272) ⊢ |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
      have h1 := bupd_uninit_join_off spF (o1 := 3808) (o2 := 3824) (n1 := 16) (n2 := 272) (n := 288)
        (bupd_uninit_ptsTo _ (leBytes128 (d.w5 ++ d.w4)) (by simp)) (bupd_intro _)
      have h2 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 3808) (n1 := 1104) (n2 := 288) (n := 1392)
        (bupd_intro _) h1
      have h3 := bupd_uninit_join_off spF (o1 := 2688) (o2 := 2704) (n1 := 16) (n2 := 1392) (n := 1408)
        (bupd_intro _) h2
      have h4 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2688) (n1 := 880) (n2 := 1408) (n := 2288)
        (bupd_intro _) h3
      have h5 := bupd_uninit_join_off spF (o1 := 1440) (o2 := 1808) (n1 := 368) (n2 := 2288) (n := 2656)
        (bupd_uninit_ptsTo _ tail368 ht368) h4
      have h6 := bupd_uninit_join_off spF (o1 := 936) (o2 := 1440) (n1 := 504) (n2 := 2656) (n := 3160)
        (bupd_uninit_ptsTo _ d.toBytes (by simp)) h5
      exact bupd_uninit_join_off spF (o1 := 928) (o2 := 936) (n1 := 8) (n2 := 3160) (n := 0xc60)
        (bupd_uninit_u64 _ _) h6
    refine reaches_bupd_focus hstk_hi ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine Reaches.mono_pre (by sep_rw [hlog_restore]; exact Entails.rfl) ?_
    exact apply_finish_504_none deps rb stackNeed physFloor slotsFloor paAfter saAfter
      outPtr selfPtr 5#64 (.ct1Received ct1r) d.toBytes Hd b1d0 b1e0 w200 b210
      (by unfold EpilogueStageOwn; sep_cancel)
      hsp hsp_bound hstk hout_al hout_bnd hpa hsa (by simp) hb1d0 hb1e0 hb210
      (build_ct1Recv_state m.Block outPtr ct1r d.toBytes Hd hout_bnd hd_rec)
      hcode hven2d5c
      (hpay_eq := by
        dsimp only [epiloguePayload504, epiloguePayload456, Words63.toBytes, Words8.toBytes]
        set_option linter.unusedSimpArgs false in
        simp only [word128_off16, leBytes128_append, leBytes128_append64_simp,
          extract_append64_lo, extract_append64_hi, List.append_assoc])
  · obtain ⟨hd_le, _⟩ := logVal_ls2_decide hlog_le
    exfalso; rw [hd_le] at hbr; cases hbr

private theorem hdrSent_ct1_call_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (physAvail slotsAvail : Nat)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (chunk : Chunk) (res : HeaderSentRecvChunk spqrPolyApi (spqrAuthApi F))
    (c : Words63) (hdrHi selfTail40 : List (BitVec 8)) (Hhdr : SepProp) (sp53' : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
      ptsToU64 selfPtr .full 4#64 ∗
      ptsTo (selfPtr + 8#64) .full c.toBytes ∗
      ptsTo (selfPtr + 512#64) .full hdrHi ∗ Hhdr ∗
      ptsTo (selfPtr + 888#64) .full selfTail40 ∗
      ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53'.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
      ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
      FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
      m.Heap physAvail slotsAvail ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts)
    (hhdr_sn : contracts.hdrSentSN ≤ statesRecvStackNeed deps contracts - 0x10a0)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hmsg_bnd : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hres_ok : s.recv_ct1_chunk s.uc.epoch chunk = .ok res)
    (hwf_dec : DecoderRecvWf s.receiving_ct1)
    (hpn : contracts.hdrSentPN s ≤ physAvail) (hsln : contracts.hdrSentSlN s ≤ slotsAvail)
    (hhi : hdrHi.length = 376) (htail : selfTail40.length = 40) (hlog_le : logVal.toNat ≤ 1)
    (hself_rec : ∀ dst, dst.toNat + 0x370 ≤ 2 ^ 64 →
      (ptsTo dst .full (c.toBytes ++ hdrHi) ∗ Hhdr) ⊢ ChunkedHeaderSentOwn m.Block dst .full s)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hvenF80 : pl.veneerAt statesRecvAtom.id 0xf80 = none)
    (hvenF98 : pl.veneerAt statesRecvAtom.id 0xf98 = none)
    (hven2374 : pl.veneerAt statesRecvAtom.id 0x2374 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx8 : r.x8 = selfPtr + 8#64 := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hx20 : r.x20 = (rb.sp - 0x10a0#64) + 1192#64 := by rfl)
    (hx23 : r.x23 = msgPtr := by rfl)
    (hx24 : r.x24 = s.uc.epoch := by rfl)
    (hx25 : r.x25 = (rb.sp - 0x10a0#64) + 928#64 := by rfl) :
    let stNext : States spqrPolyApi (spqrAuthApi F) := match res with
      | .stillReceiving hs' => .headerSent hs'
      | .done ct1r => .ct1Received ct1r
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x0f74#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - contracts.hdrSentPN s ≤ pa ∧ slotsAvail - contracts.hdrSentSlN s ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := stNext }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗
          (ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗ LogFilterOff pl dqLog logVal ∗ postRest))) := by
  dsimp only
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have hr : r = { r with
      sp := spF, x8 := selfPtr + 8#64, x19 := outPtr, x20 := spF + 1192#64,
      x23 := msgPtr, x24 := s.uc.epoch, x25 := spF + 928#64 } := by
    cases r; dsimp only at hrsp hx8 hx19 hx20 hx23 hx24 hx25 ⊢
    subst hrsp hx8 hx19 hx20 hx23 hx24 hx25; rfl
  rw [hr]
  refine reaches_split_uninit_focus (spF + 0x710#64) 880 16 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  have h2688 : (spF + 0x710#64) + 880#64 = spF + 2688#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2688]
  have hm_self := ptsTo_merge_off selfPtr 8 512 c.toBytes hdrHi (by simp) (by simp [hhi])
  refine Reaches.mono_pre (by sep_rw [Entails.of_eq hm_self]; exact Entails.rfl) ?_
  refine reaches_subAtom_in statesRecvAtom hdrSentEqPreSubAtom 0xf68 0x0c hcode rfl
    hdrSentEqPreSubAtom_ok fun _ liftSym liftAtom => ?_
  have hvenF80Sub : (shiftAtomPl pl statesRecvAtom.id hdrSentEqPreSubAtom.id 0xf68).veneerAt
      hdrSentEqPreSubAtom.id 0x18 = none := shiftAtomPl_veneer_none rfl hvenF80
  have hvenF98Sub : (shiftAtomPl pl statesRecvAtom.id hdrSentEqPreSubAtom.id 0xf68).veneerAt
      hdrSentEqPreSubAtom.id 0x30 = none := shiftAtomPl_veneer_none rfl hvenF98
  obtain ⟨h3a0_bnd, h3a0_m8⟩ := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x3a0) (sz := 880)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h710_bnd, h710_m8⟩ := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x710) (sz := 880)
    (by decide) (by decide) (by decide) (by decide)
  have hself8_bnd : (selfPtr + 8#64).toNat + 880 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  obtain ⟨hmp1, hmp2, hmp3⟩ := memcpy_pure (c.toBytes ++ hdrHi) (spF + 1808#64) (selfPtr + 8#64)
    880#64 880 (by decide) (by simp [hhi]) h710_bnd hself8_bnd
  have hmc_sn : 0 ≤ statesRecvStackNeed deps contracts - 4256 := Nat.zero_le _
  dsimp only [spF] at hmp1 hmp2 hmp3 ⊢
  unfold FrameSavedOwn
  sym_block 3
  sym_call (liftSym (deps.memcpy_ok .full (c.toBytes ++ hdrHi)))
  have hself_free : (ptsToU64 selfPtr .full 4#64 ∗ ptsTo (selfPtr + 8#64) .full (c.toBytes ++ hdrHi) ∗
      ptsTo (selfPtr + 888#64) .full selfTail40) ⊢ |==> ptsToUninit selfPtr 0x3a0 := by
    have h2 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 888) (n1 := 880) (n2 := 40) (n := 920)
      (bupd_uninit_ptsTo _ (c.toBytes ++ hdrHi) (by simp [hhi])) (bupd_uninit_ptsTo _ selfTail40 htail)
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 0x3a0) (bupd_uninit_u64 _ _) h2
  refine reaches_bupd_focus hself_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
  have h710_own := hself_rec ((rb.sp - 0x10a0#64) + 1808#64) h710_bnd
  refine Reaches.mono_pre (by sep_rw [h710_own]; exact Entails.rfl) ?_
  have hchunk_bnd : (msgPtr + 10#64).toNat + 34 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  sym_block 5
  sym_call (liftAtom (contracts.hdr_sent_ok ((rb.sp - 0x10a0#64) + 928#64)
    ((rb.sp - 0x10a0#64) + 1808#64) (msgPtr + 10#64)
    dqMsg s s.uc.epoch chunk res physAvail slotsAvail) (by decide))
  refine reaches_open_exists (fun paAfter => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun saAfter => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in
    (physAvail - contracts.hdrSentPN s ≤ paAfter ∧ slotsAvail - contracts.hdrSentSlN s ≤ saAfter)
    fun ⟨hpa, hsa⟩ => ?_
  cases res with
  | stillReceiving hs' =>
    dsimp only [HeaderSentRecvCt1OutOwn]
    refine reaches_pure_in (DecoderRecvWf hs'.receiving_ct1) fun _ => ?_
    refine reaches_reloc_hdrSent_at m.Block (rb.sp - 0x10a0#64) 928 1432 hs' rfl
      fun c' hdrHi' Hhdr' hhi' hc'_ne2 _ hhdr_rec' => ?_
    refine Reaches.mono_pre (by
      sep_rw [Entails.of_eq (ptsTo_words63_off (rb.sp - 0x10a0#64) 928 1056 1184 1312 c' rfl rfl rfl)]
      exact Entails.rfl) ?_
    dsimp only [w63_s0, w8BytesB]; simp only [List.append_assoc]
    sym_block 2
    sym_branch hbr
    · have hpc228c : (shiftAtomPl pl statesRecvAtom.id hdrSentEqPreSubAtom.id 0xf68).atomAddr
          hdrSentEqPreSubAtom.id + 0x1324#64 = pl.atomAddr statesRecvAtom.id + 0x228c#64 := by
        rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
      rw [hpc228c]
      refine reaches_refold_words63 (rb.sp - 0x10a0#64) 928 1056 1184 1312 c' rfl rfl rfl (hk := ?_)
      have hlog_restore : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
          LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
      refine Reaches.mono_pre (by sep_rw [hlog_restore]; exact Entails.rfl) ?_
      exact hdrSent_still_post_ok deps rb (statesRecvStackNeed deps contracts)
        (physAvail - contracts.hdrSentPN s) (slotsAvail - contracts.hdrSentSlN s) paAfter saAfter
        outPtr selfPtr hs' c' hdrHi' Hhdr' sp53' b1d0 b1e0 w200 b210 b390
        (by unfold FrameSavedOwn; sep_cancel)
        hsp hsp_bound hstk rfl rfl rfl rfl rfl
        hout_al hout_bnd hpa hsa hhi' hhdr_rec' hb1d0 hb1e0 hb210 hb390 hcode hven2374 hven2d5c
    · exfalso
      simp only [bne_eq_false_iff_eq] at hbr
      exact hc'_ne2 hbr
  | done ct1r =>
    dsimp only [HeaderSentRecvCt1OutOwn]
    refine reaches_open_exists (fun tail368 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_pure_in (((rb.sp - 0x10a0#64) + 928#64).toNat + 0x370 ≤ 2 ^ 64 ∧ tail368.length = 368)
      fun ⟨_, ht368⟩ => ?_
    have h936 : ((rb.sp - 0x10a0#64) + 928#64) + 8#64 = (rb.sp - 0x10a0#64) + 936#64 := by
      rw [BitVec.add_assoc]; rfl
    have h1440 : ((rb.sp - 0x10a0#64) + 928#64) + 0x200#64 = (rb.sp - 0x10a0#64) + 1440#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [h936, h1440]
    sym_block 3
    have hpcFa8 : (shiftAtomPl pl statesRecvAtom.id hdrSentEqPreSubAtom.id 0xf68).atomAddr
        hdrSentEqPreSubAtom.id + 0x40#64 = pl.atomAddr statesRecvAtom.id + 0x0fa8#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpcFa8]
    refine Reaches.mono_pre (by
      sep_rw [Entails.of_eq (ptsTo_sp53_split (rb.sp - 0x10a0#64) 0#64 sp53')]
      exact Entails.rfl) ?_
    refine Reaches.mono_post ?_
      (hdrSent_done_post_ok deps rb (statesRecvStackNeed deps contracts)
        (physAvail - contracts.hdrSentPN s) (slotsAvail - contracts.hdrSentSlN s) paAfter saAfter
        outPtr selfPtr dqLog logVal ct1r tail368 b1d0 b1e0 w200 b210 b390
        (postRest := ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗ postRest)
        (by unfold FrameSavedOwn; sep_cancel)
        hsp hsp_bound hstk hout_al hout_bnd hpa hsa ht368 hlog_le
        (by simp) (by simp) (by simp) hb1d0 hb1e0 hb210 hb390 hcode hven2d5c)
    intro _
    exact sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_mono fun _ => sepExists_mono fun _ =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (by sep_perm))))))))

theorem arm_headerSent_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.headerSent s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.headerSent s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.headerSent s))
        (statesRecvSlotsNeed deps contracts (.headerSent s))
        (statesRecvStackNeed deps contracts)) := by
  have hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hven384 := hpl.ven_states_recv 0x384 (by decide)
  have hvenF80 := hpl.ven_states_recv 0xf80 (by decide)
  have hvenF98 := hpl.ven_states_recv 0xf98 (by decide)
  have hven1b58 := hpl.ven_states_recv 0x1b58 (by decide)
  have hven1d8c := hpl.ven_states_recv 0x1d8c (by decide)
  have hven2374 := hpl.ven_states_recv 0x2374 (by decide)
  have hven2d5c := hpl.ven_states_recv 0x2d5c (by decide)
  obtain ⟨hstk, hdrop_sn, _, _, _, hhdr_sn, _, _⟩ := sendEk_callee_stack_bounds deps contracts
  have hwf_dec : DecoderRecvWf s.receiving_ct1 := hwf
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed]
  refine reaches_statesRecv_post ?_
  refine reaches_pure_in
    (rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      !((States.headerSent s : States spqrPolyApi (spqrAuthApi F)).recv K msg).isPanic ∧
      contracts.hdrSentPN s ≤ physAvail ∧ contracts.hdrSentSlN s ≤ slotsAvail)
    fun ⟨hx0, hx1, hx2, _, hout_al, hout_bnd, _, hself_al, hself_bnd,
      _, _, hmsg_bnd, hno_panic, hpn, hsln⟩ => ?_
  subst hx0 hx1 hx2
  generalize hres_recv :
    (States.headerSent s : States spqrPolyApi (spqrAuthApi F)).recv K msg = recvRes at hno_panic ⊢
  have hlog_open : LogFilterOff pl dqLog logVal ⊢
      ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal := Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hlog_open]; exact Entails.rfl) ?_
  refine reaches_pure_in (logVal.toNat ≤ 1) fun hlog_le => ?_
  have hlog_restore : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
      LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
  dsimp only [StatesOwn]
  refine reaches_open_exists (fun selfTail40 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in (rb.x1.toNat + 0x3a0 ≤ 2 ^ 64 ∧ selfTail40.length = 40) fun ⟨_, htail⟩ => ?_
  refine reaches_reloc_hdrSent_at m.Block rb.x1 8 512 s rfl
    fun c hdrHi Hhdr hhi _ hc_ep hself_rec => ?_
  have hc_eta : ({ c with w3 := s.uc.epoch } : Words63) = c := by
    cases c; dsimp only at hc_ep ⊢; subst hc_ep; rfl
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (prologue_dispatch_ok rb (statesRecvStackNeed deps contracts) 4#64 0x02ac#64
      hsp hstk hself_bnd hself_al hcode hjt (by unfold ValidRecvTagEntry; simp)
      fun w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bound => ?_)
  rcases bs_words53 hsp424 with ⟨sp53, rfl⟩
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  refine reaches_msg_epoch rb.x2 dqMsg msg fun Hmsg hmsg_restore => ?_
  refine reaches_subAtom_in statesRecvAtom hdrSentEntrySubAtom 0x2ac 0 hcode rfl
    hdrSentEntrySubAtom_ok fun _ _ _ => ?_
  unfold EpilogueStageOwn
  let s2Pre := (leBytes64 sp53.b4.w7 ++ w8BytesB sp53.b5) ++
    ((leBytes64 sp53.w0 ++ leBytes64 sp53.w1) ++ leBytes64 sp53.w2)
  have hs2_eq : sp53_s2 sp53 = s2Pre ++ (leBytes64 sp53.w3 ++ leBytes64 sp53.w4) := by
    dsimp only [sp53_s2, s2Pre]; simp only [List.append_assoc]
  let cTail56 := ((leBytes64 c.w0 ++ leBytes64 c.w1) ++ (leBytes64 c.w2 ++ leBytes64 c.w3)) ++
    ((leBytes64 c.w4 ++ leBytes64 c.w5) ++ leBytes64 c.w6)
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsTo_sp53_split spF 0#64 sp53)]
    sep_rw [Entails.of_eq (ptsTo_words63_off rb.x1 8 136 264 392 c rfl rfl rfl)]
    dsimp only [w63_s1, w63_s2, w63_s3]
    sep_rw [Entails.of_eq (ptsTo_merge_off rb.x1 136 200 (w8BytesB c.b2) (w8BytesB c.b3) (by simp) (by simp)).symm]
    sep_rw [Entails.of_eq (ptsTo_merge_off rb.x1 264 328 (w8BytesB c.b4) (w8BytesB c.b5) (by simp) (by simp)).symm]
    sep_rw [Entails.of_eq (ptsTo_merge_off rb.x1 392 456 (w8BytesB c.b6) cTail56 (by simp) (by dsimp only [cTail56]; simp)).symm]
    rw [hs2_eq]
    sep_rw [Entails.of_eq (ptsTo_merge_off spF 320 416 s2Pre
      (leBytes64 sp53.w3 ++ leBytes64 sp53.w4) (by dsimp only [s2Pre]; simp) (by dsimp only [s2Pre]; simp)).symm]
    exact Entails.rfl) ?_
  let bg0 : SepProp :=
    ctx ∗ ptsToUninit rb.x0 960 ∗ ptsToU64 rb.x1 .full 4#64 ∗
    ptsTo (rb.x1 + 512#64) .full hdrHi ∗ Hhdr ∗ ptsTo (rb.x1 + 888#64) .full selfTail40 ∗ Hmsg ∗
    ptsTo (spF + 160#64) .full (sp53_s1 sp53) ∗ ptsTo (spF + 320#64) .full s2Pre ∗
    ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
    ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
    ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗
    ptsTo (spF + 0x390#64) .full b390 ∗
    ptsToUninit (spF + 0x3a0#64) 0x370 ∗ ptsToUninit (spF + 0x710#64) 0x380 ∗
    ptsToUninit (spF + 0xa90#64) 0x570 ∗
    ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
    FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗ m.Heap physAvail slotsAvail
  refine Reaches.mono_pre (by
    dsimp only [bg0]
    sep_perm : _ ⊢
      CodeAtomLoaded hdrSentEntrySubAtom (shiftAtomPl pl statesRecvAtom.id hdrSentEntrySubAtom.id 0x2ac) ∗
      regsOwn
        { rb with
          x8 := w8, x9 := w9, x10 := w10, x11 := w11, x12 := rb.x0 + 0x108#64,
          x19 := rb.x0, x20 := spF + 0x4a8#64, x21 := 4#64, x22 := spF + 0x710#64,
          x23 := rb.x2, x24 := spF + 0xee0#64, x25 := spF + 0x3a0#64,
          x26 := spF + 0x818#64, x27 := spF + 0xa90#64, x28 := rb.x1 + 0x108#64,
          x29 := spF + 0x1040#64, sp := spF, pstate := ps0 } ∗
      ptsToU64 rb.x2 dqMsg msg.epoch ∗
      ptsTo (rb.x1 + 8#64) .full (w63_s0 c) ∗
      ptsTo (rb.x1 + 136#64) .full (w8BytesB c.b2) ∗ ptsTo (rb.x1 + 200#64) .full (w8BytesB c.b3) ∗
      ptsTo (rb.x1 + 264#64) .full (w8BytesB c.b4) ∗ ptsTo (rb.x1 + 328#64) .full (w8BytesB c.b5) ∗
      ptsTo (rb.x1 + 392#64) .full (w8BytesB c.b6) ∗ ptsTo (rb.x1 + 456#64) .full cTail56 ∗
      ptsTo spF .full (sp53_s0 0#64 sp53) ∗
      ptsTo (spF + 416#64) .full (leBytes64 sp53.w3 ++ leBytes64 sp53.w4) ∗
      ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
      ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗ bg0) ?_
  generalize hbg : bg0 = restBg
  dsimp only [spF, sp53_s0, w63_s0, cTail56, w8BytesB]
  simp only [List.append_assoc]
  sym_block 34
  subst hbg
  dsimp only [bg0, spF, s2Pre, w8BytesB]
  refine reaches_join_off rb.x1 136 200 ?_
  refine reaches_join_off rb.x1 264 328 ?_
  refine reaches_join_off rb.x1 392 456 ?_
  refine reaches_join_off (rb.sp - 0x10a0#64) 320 416 ?_
  simp only [word128_off16, List.append_assoc]
  refine Reaches.mono_pre (by sep_rw [hmsg_restore]; exact Entails.rfl) ?_
  rw [hc_ep]
  rcases epoch_trichotomy msg.epoch s.uc.epoch with hep_eq | hep_gt | hep_lt
  · -- `=` (`msg.epoch = s.uc.epoch`)
    rw [hep_eq]
    have hbeq : (s.uc.epoch == s.uc.epoch) = true := beq_self_eq_true _
    have hlt_irrefl : decide (s.uc.epoch < s.uc.epoch) = false := decide_eq_false (BitVec.lt_irrefl _)
    have hle_refl : decide (s.uc.epoch ≤ s.uc.epoch) = true := decide_eq_true (BitVec.le_refl _)
    set_option linter.unusedSimpArgs false in
    simp only [hbeq, hlt_irrefl, hle_refl, ↓reduceIte]
    sym_block 1
    have hpcF68 : (shiftAtomPl pl statesRecvAtom.id hdrSentEntrySubAtom.id 0x2ac).atomAddr
        hdrSentEntrySubAtom.id + 0xcbc#64 = pl.atomAddr statesRecvAtom.id + 0x0f68#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpcF68]
    refine reaches_msg_ct1 rb.x2 dqMsg msg (fun chunk Hmsg_rest hp_ct1 hmsg_rec1 => ?_)
      (fun tag Hmsg_rest hb5 hnot_ct1 hmsg_rec1 => ?_)
    · -- `.ct1 chunk` -> `0x0f74`
      have hrecv_eq : (States.headerSent s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
          (do let res ← StatesResult.ofPanic (s.recv_ct1_chunk msg.epoch chunk)
              match res with
              | .stillReceiving s' => .ok { key := none, state := .headerSent s' }
              | .done s' => .ok { key := none, state := .ct1Received s' }) := by
        simp only [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch,
          hep_eq, hp_ct1, gt_iff_lt, BitVec.lt_irrefl, ↓reduceIte, Bind.bind, Except.bind]
        cases StatesResult.ofPanic (s.recv_ct1_chunk s.uc.epoch chunk) with
        | error _ => rfl
        | ok r => cases r <;> rfl
      rw [← hres_recv, hrecv_eq] at hno_panic ⊢
      have hnp : !(StatesResult.ofPanic (s.recv_ct1_chunk msg.epoch chunk)).isPanic = true := by
        cases h : StatesResult.ofPanic (s.recv_ct1_chunk msg.epoch chunk) with
        | ok r => cases r <;> rfl
        | error e => cases e <;> simp [h, Bind.bind, Except.bind, StatesResult.isPanic,
            CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hno_panic ⊢
      obtain ⟨res, hres_ok⟩ := ofPanic_ok_of_not_isPanic hnp
      simp only [hres_ok, StatesResult.ofPanic, Bind.bind, Except.bind]
      rw [hep_eq] at hres_ok
      refine reaches_subAtom_in statesRecvAtom hdrSentEqPreSubAtom 0xf68 0 hcode rfl
        hdrSentEqPreSubAtom_ok fun _ _ _ => ?_
      sym_block 3
      have hpcF74 : (shiftAtomPl pl statesRecvAtom.id hdrSentEqPreSubAtom.id 0xf68).atomAddr
          hdrSentEqPreSubAtom.id + 0x0c#64 = pl.atomAddr statesRecvAtom.id + 0x0f74#64 := by
        rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
      rw [hpcF74]
      refine reaches_refold_words63 rb.x1 8 136 264 392 { c with w3 := s.uc.epoch } rfl rfl rfl
        (hk := ?_)
      rw [hc_eta]
      let sp53' : Words53 :=
        { sp53 with b0 := { sp53.b0 with w4 := c.b1.w7 }, w3 := c.b6.w6, w4 := c.b6.w7 }
      refine Reaches.mono_post ?_
        (hdrSent_ct1_call_ok deps contracts rb physAvail slotsAvail
          rb.x0 rb.x1 rb.x2 dqMsg dqLog logVal s chunk res c hdrHi selfTail40 Hhdr sp53'
          b1d0 b1e0 w200 b210 b390
          (postRest := ptsToU64 rb.x2 dqMsg msg.epoch ∗
            ptsToU8 (rb.x2 + 8#64) dqMsg 5#8 ∗ Hmsg_rest)
          (by
            rw [ptsTo_sp53_split (rb.sp - 0x10a0#64) 0#64 sp53']
            dsimp only [spF, sp53', sp53_s0, sp53_s2, w8BytesB]
            simp only [leBytes128_append64_simp, List.append_assoc]
            unfold EpilogueStageOwn; sep_cancel)
          hsp hsp_bound hstk hhdr_sn hout_al hout_bnd hself_bnd hmsg_bnd hres_ok hwf_dec
          hpn hsln hhi htail hlog_le hself_rec hb1d0 hb1e0 hb210 hb390
          hcode hvenF80 hvenF98 hven2374 hven2d5c)
      intro _
      exact sepConj_mono_right _ (sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepExists_mono fun _ => sepExists_mono fun _ => by
            cases res <;> dsimp only <;>
              (sep_rw [hmsg_rec1]; sep_perm)))))
    · -- non-`.ct1` -> `0x1d28`
      have hrecv_eq : (States.headerSent s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
          .ok { key := none, state := .headerSent s } := by
        have hlt_irrefl' : ¬ (s.uc.epoch < s.uc.epoch) := BitVec.lt_irrefl _
        cases hpay : msg.payload with
        | ct1 ch => exact False.elim (hnot_ct1 ch hpay)
        | _ =>
          dsimp only [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch]
          rw [hep_eq, hpay]; dsimp only; simp only [gt_iff_lt, hlt_irrefl', ↓reduceIte]
      rw [← hres_recv, hrecv_eq]
      refine reaches_subAtom_in statesRecvAtom hdrSentEqPreSubAtom 0xf68 0 hcode rfl
        hdrSentEqPreSubAtom_ok fun _ _ _ => ?_
      sym_block 2
      sym_branch hbr5
      · have hpc1d28 : (shiftAtomPl pl statesRecvAtom.id hdrSentEqPreSubAtom.id 0xf68).atomAddr
            hdrSentEqPreSubAtom.id + 0xdc0#64 = pl.atomAddr statesRecvAtom.id + 0x1d28#64 := by
          rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
        rw [hpc1d28]
        refine Reaches.mono_pre (by sep_rw [hmsg_rec1, hlog_restore]; exact Entails.rfl) ?_
        exact hdrSent_copy376_badtag_ok deps rb (statesRecvStackNeed deps contracts)
          (physAvail - contracts.hdrSentPN s) (slotsAvail - contracts.hdrSentSlN s) physAvail slotsAvail
          rb.x0 rb.x1 s { c with w3 := s.uc.epoch } hdrHi selfTail40 Hhdr sp53
          b1d0 b1e0 w200 b210 b390
          (by
            dsimp only [spF, sp53_s0, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
            simp only [List.append_assoc]; unfold EpilogueStageOwn; sep_cancel)
          hsp hsp_bound hstk (Nat.sub_le _ _) (Nat.sub_le _ _) hout_al hout_bnd
          hself_al hself_bnd hhi htail (by rw [hc_eta]; exact hself_rec)
          hb1d0 hb1e0 hb210 hb390 hcode hven1d8c hven2d5c
          (hpay_pre := by
            dsimp only [epiloguePayload880, epiloguePayload504, epiloguePayload456,
              Words63.toBytes, Words8.toBytes]
            set_option linter.unusedSimpArgs false in
            simp only [word128_off16, leBytes128_append, leBytes128_eq_append_leBytes64,
              leBytes128_append64_simp, extract_append64_lo, extract_append64_hi,
              List.append_assoc])
      · exfalso
        simp only [bne_eq_false_iff_eq] at hbr5
        have hlt8 := tag.isLt
        have htag : tag.toNat = 5 := by have := congrArg BitVec.toNat hbr5; simp at this; omega
        have hbv : tag = 5#8 := BitVec.eq_of_toNat_eq htag
        rw [hbv] at hb5; cases hb5
  · -- `>` (`s.uc.epoch < msg.epoch`) -> `0x0338`
    have hrecv_eq : (States.headerSent s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
        .error (.err (.epochOutOfRange msg.epoch)) := by
      simp only [States.recv,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch,
        gt_iff_lt, hep_gt, ↓reduceIte]
    rw [← hres_recv, hrecv_eq]
    obtain ⟨hd1, hd2, hd3, hd4⟩ := epoch_gt_decide hep_gt
    set_option linter.unusedSimpArgs false in
    simp only [hd1, hd2, hd3, hd4, ↓reduceIte]
    sym_block 1
    have hpc338 : (shiftAtomPl pl statesRecvAtom.id hdrSentEntrySubAtom.id 0x2ac).atomAddr
        hdrSentEntrySubAtom.id + 0x8c#64 = pl.atomAddr statesRecvAtom.id + 0x0338#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc338]
    refine reaches_refold_words63 rb.x1 8 136 264 392 { c with w3 := s.uc.epoch } rfl rfl rfl
      (hk := ?_)
    rw [hc_eta]
    have hm_self := ptsTo_merge_off rb.x1 8 512 c.toBytes hdrHi (by simp) (by simp [hhi])
    have hown := hself_rec (rb.x1 + 8#64) (add_ofNat_bound (by omega))
    refine Reaches.mono_pre (by
      sep_rw [Entails.of_eq hm_self]; sep_rw [hown]; sep_rw [hlog_restore]; exact Entails.rfl) ?_
    exact hdrSent_gt_tailcall_ok deps rb (statesRecvStackNeed deps contracts)
      (physAvail - contracts.hdrSentPN s) (slotsAvail - contracts.hdrSentSlN s) physAvail slotsAvail
      rb.x0 rb.x1 msg.epoch s selfTail40 b1d0 b1e0 w200 b210 b390
      (by unfold EpilogueStageOwn; sep_cancel)
      hsp hsp_bound hstk hdrop_sn (Nat.sub_le _ _) (Nat.sub_le _ _)
      hout_al hout_bnd hself_bnd htail
      (by simp) (by simp) (by simp [leBytes128])
      hb1d0 hb1e0 hb210 hb390 hcode hven384
  · -- `<` (`msg.epoch < s.uc.epoch`) -> `0x0338 -> 0x1af4`
    have hrecv_eq : (States.headerSent s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
        .ok { key := none, state := .headerSent s } := by
      have hng : ¬ (s.uc.epoch < msg.epoch) := by rw [BitVec.lt_def] at *; omega
      simp only [States.recv,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch,
        gt_iff_lt, hng, hep_lt, ↓reduceIte]
    rw [← hres_recv, hrecv_eq]
    obtain ⟨hd1, hd2, hd3, hd4⟩ := epoch_lt_decide hep_lt
    set_option linter.unusedSimpArgs false in
    simp only [hd1, hd2, hd3, hd4, ↓reduceIte]
    sym_block 3
    have hpc1af4 : (shiftAtomPl pl statesRecvAtom.id hdrSentEntrySubAtom.id 0x2ac).atomAddr
        hdrSentEntrySubAtom.id + 0x1848#64 = pl.atomAddr statesRecvAtom.id + 0x1af4#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc1af4]
    refine Reaches.mono_pre (by sep_rw [hlog_restore]; exact Entails.rfl) ?_
    exact hdrSent_copy376_lt_ok deps rb (statesRecvStackNeed deps contracts)
      (physAvail - contracts.hdrSentPN s) (slotsAvail - contracts.hdrSentSlN s) physAvail slotsAvail
      rb.x0 rb.x1 s { c with w3 := s.uc.epoch } hdrHi selfTail40 Hhdr sp53
      b1d0 b1e0 w200 b210 b390
      (by
        dsimp only [spF, sp53_s0, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
        simp only [List.append_assoc]; unfold EpilogueStageOwn; sep_cancel)
      hsp hsp_bound hstk (Nat.sub_le _ _) (Nat.sub_le _ _) hout_al hout_bnd
      hself_al hself_bnd hhi htail (by rw [hc_eta]; exact hself_rec)
      hb1d0 hb1e0 hb210 hb390 hcode hven1b58 hven2d5c
      (hpay_pre := by
        dsimp only [epiloguePayload880, epiloguePayload504, epiloguePayload456,
          Words63.toBytes, Words8.toBytes]
        set_option linter.unusedSimpArgs false in
        simp only [word128_off16, leBytes128_append, leBytes128_eq_append_leBytes64,
          leBytes128_append64_simp, extract_append64_lo, extract_append64_hi,
          List.append_assoc])

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkHdr
