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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1PostAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Aux

/-!
# SPQR v1.6.0 `States::recv` `SendEk::EkSentCt1Received` Post-Call Branches (`StatesRecvArmEkSentCt1Post`)

Proves the three `0x0b14` post-call continuations (`.error`, `.stillReceiving`, `.done`) for
`arm_ekSentCt1Received_ok` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Post

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_mono_right sepExists_intro sepExists_mono
  pure_sepConj_intro_left bupd_intro)
open Carbon.Pure (leBytes128_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (EpochSecret Error MlKem spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (extMaxLogLevelFilterSym)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom StatesRecvResultOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  DecoderRecvWf LogFilterOff resultErrNicheWord)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (EkSentCt1RecvCt2ResOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  sp_sub_add_bnd_al8 leBytes128_append64_simp
  relocatable_spqrErrorOwn
  reaches_open_exists reaches_reloc_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_symAddr_apply
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 FrameSavedOwn EpilogueStageOwn states_recv_err_epilogue
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms (
  ekSentDonePreSubAtom ekSentDonePreSubAtom_ok
  ekSentDonePostSubAtom ekSentDonePostSubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2 (
  ekSentAd0SubAtom ekSentAd0SubAtom_ok
  ekSentC48SubAtom ekSentC48SubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (
  Words8 Words53 Words63 bs_words2 bs_words3
  Words8.toBytes_length Words53.toBytes_length Words63.toBytes_length
  epiloguePayload456 epiloguePayload504
  reaches_pure_in reaches_merge_ptsTo_off logVal_ls2_decide
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux (
  reaches_subAtom_in w8BytesB w8BytesB_length
  w63_s0 w63_s0_length w63_s1_length w63_s2_length w63_s3_length
  sp53_s0 sp53_s0_length sp53_s1_length sp53_s2_length
  ptsTo_words63_off ptsTo_sp53_split reaches_reclaim_sp53
  extract_append64_lo extract_append64_hi
  build_ekSentCt1_state apply_finish_504_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Aux (
  reaches_reloc_ekSentCt1_words nhrPayload456 nhrPayload456_length reaches_reloc_done_words
  ek3a0_s2 ek3a0_s2_length finish_0x2ccc_456_some
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1PostAux (
  word128_off16 word128_off16_rest
  b30b_s1 b30b_s2 b30b_s3 b30b_s1_length b30b_s2_length b30b_s3_length
  reaches_refold_b30b
  sp160B30b sp320B30b sp160B30b_length sp320B30b_length
  regsB30a regsB30b ekSent_b14_to_bc0 ekSent_bc0_to_c44 reaches_focus_active
)

export LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1PostAux (
  word128_off16 word128_off16_rest
)

attribute [local simp]
  Words8.toBytes_length Words53.toBytes_length Words63.toBytes_length
  w8BytesB_length w63_s0_length w63_s1_length w63_s2_length w63_s3_length
  sp53_s0_length sp53_s1_length sp53_s2_length
  ek3a0_s2_length nhrPayload456_length
  b30b_s1_length b30b_s2_length b30b_s3_length
  sp160B30b_length sp320B30b_length

theorem ekSent_err_0x0b14_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr : BitVec 64) (err : Error) (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) {a80Bs a90Bs : List (BitVec 8)}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      EkSentCt1RecvCt2ResOwn (F := F) m.Block ((rb.sp - 0x10a0#64) + 928#64) .full
        (.error (.err err)) ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1432#64) 376 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 504 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2312#64) 376 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2688#64) .full a80Bs ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full a90Bs ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 0x560 ∗
      FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (ha80 : a80Bs.length = 16) (ha90 : a90Bs.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0xb14#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err err)) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have h936_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 936) (sz := 24)
    (by decide) (by decide) (by decide) (by decide)
  dsimp only [EkSentCt1RecvCt2ResOwn]
  refine reaches_open_exists (fun errTail => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in (((rb.sp - 0x10a0#64) + 928#64).toNat + 0x1f8 ≤ 2 ^ 64 ∧ errTail.length = 472)
    fun ⟨_, herrTail⟩ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_reloc_focus (ptr := spF + 936#64) (relocatable_spqrErrorOwn err)
    h936_al.1 (fun errBs Herr herr_len herr_rec => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  rcases bs_words3 herr_len with ⟨e0, e1, e2, rfl⟩
  refine reaches_merge_ptsTo_off spF 928 936 (leBytes64 resultErrNicheWord)
    (leBytes64 e0 ++ (leBytes64 e1 ++ leBytes64 e2)) (by simp) (by simp) ?_
  have hr : r = { r with sp := spF, x19 := outPtr } := by
    cases r; dsimp only at hrsp hx19 ⊢; subst hrsp hx19; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom ekSentAd0SubAtom 0xad0 0x44 hcode rfl
    ekSentAd0SubAtom_ok fun _ _ _ => ?_
  unfold EpilogueStageOwn
  dsimp only [spF]
  sym_block 6
  sym_branch _hbr
  have hpc1788 : (shiftAtomPl pl statesRecvAtom.id ekSentAd0SubAtom.id 0xad0).atomAddr
      ekSentAd0SubAtom.id + 0xcb8#64 = pl.atomAddr statesRecvAtom.id + 0x1788#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc1788]
  have hlo : (ptsTo spF .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      ptsToU64 (spF + 432#64) .full w1b0 ∗
      ptsToU64 (spF + 440#64) .full w1b8 ∗
      ptsToU64 (spF + 448#64) .full w1c0) ⊢ |==> ptsToUninit spF 0x1c8 := by
    have j1 := bupd_uninit_join_off spF (o1 := 440) (o2 := 448) (n1 := 8) (n2 := 8) (n := 16)
      (bupd_uninit_u64 _ w1b8) (bupd_uninit_u64 _ w1c0)
    have j2 := bupd_uninit_join_off spF (o1 := 432) (o2 := 440) (n1 := 8) (n2 := 16) (n := 24)
      (bupd_uninit_u64 _ w1b0) j1
    exact bupd_uninit_join_zero spF (n1 := 432) (n2 := 24) (n := 0x1c8)
      (bupd_uninit_ptsTo spF _ (n := 432) (by simp)) j2
  refine reaches_bupd_focus hlo ?_ (hperm := by sep_frame; try exact Entails.rfl)
  let hdr32 := leBytes64 resultErrNicheWord ++ (leBytes64 e0 ++ (leBytes64 e1 ++ leBytes64 e2))
  have hhi : (ptsTo (spF + 464#64) .full b1d0 ∗
      ptsTo (spF + 480#64) .full b1e0 ∗
      ptsToU64 (spF + 512#64) .full w200 ∗
      ptsToUninit (spF + 520#64) 8 ∗
      ptsTo (spF + 528#64) .full b210 ∗
      ptsToUninit (spF + 904#64) 8 ∗
      ptsTo (spF + 912#64) .full b390 ∗
      ptsTo (spF + 928#64) .full hdr32 ∗
      ptsTo (spF + 960#64) .full errTail ∗
      ptsToUninit (spF + 1432#64) 376 ∗
      ptsToUninit (spF + 1808#64) 504 ∗
      ptsToUninit (spF + 2312#64) 376 ∗
      ptsTo (spF + 2688#64) .full a80Bs ∗
      ptsTo (spF + 2704#64) .full a90Bs ∗
      ptsToUninit (spF + 2720#64) 0x560) ⊢ |==> ptsToUninit (spF + 0x1d0#64) 0xe30 := by
    have k1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 2720) (n1 := 16) (n2 := 0x560) (n := 1392)
      (bupd_uninit_ptsTo _ a90Bs ha90) (bupd_intro _)
    have k2 := bupd_uninit_join_off spF (o1 := 2688) (o2 := 2704) (n1 := 16) (n2 := 1392) (n := 1408)
      (bupd_uninit_ptsTo _ a80Bs ha80) k1
    have k3 := bupd_uninit_join_off spF (o1 := 2312) (o2 := 2688) (n1 := 376) (n2 := 1408) (n := 1784)
      (bupd_intro _) k2
    have k4 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2312) (n1 := 504) (n2 := 1784) (n := 2288)
      (bupd_intro _) k3
    have k5 := bupd_uninit_join_off spF (o1 := 1432) (o2 := 1808) (n1 := 376) (n2 := 2288) (n := 2664)
      (bupd_intro _) k4
    have k6 := bupd_uninit_join_off spF (o1 := 960) (o2 := 1432) (n1 := 472) (n2 := 2664) (n := 3136)
      (bupd_uninit_ptsTo _ errTail herrTail) k5
    have k7 := bupd_uninit_join_off spF (o1 := 928) (o2 := 960) (n1 := 32) (n2 := 3136) (n := 3168)
      (bupd_uninit_ptsTo _ hdr32 (n := 32) rfl) k6
    have k8 := bupd_uninit_join_off spF (o1 := 912) (o2 := 928) (n1 := 16) (n2 := 3168) (n := 3184)
      (bupd_uninit_ptsTo _ b390 hb390) k7
    have k9 := bupd_uninit_join_off spF (o1 := 904) (o2 := 912) (n1 := 8) (n2 := 3184) (n := 3192)
      (bupd_intro _) k8
    have k10 := bupd_uninit_join_off spF (o1 := 528) (o2 := 904) (n1 := 376) (n2 := 3192) (n := 3568)
      (bupd_uninit_ptsTo _ b210 hb210) k9
    have k11 := bupd_uninit_join_off spF (o1 := 520) (o2 := 528) (n1 := 8) (n2 := 3568) (n := 3576)
      (bupd_intro _) k10
    have k12 := bupd_uninit_join_off spF (o1 := 512) (o2 := 520) (n1 := 8) (n2 := 3576) (n := 3584)
      (bupd_uninit_u64 _ w200) k11
    have k13 := bupd_uninit_join_off spF (o1 := 480) (o2 := 512) (n1 := 32) (n2 := 3584) (n := 3616)
      (bupd_uninit_ptsTo _ b1e0 hb1e0) k12
    exact bupd_uninit_join_off spF (o1 := 464) (o2 := 480) (n1 := 16) (n2 := 3616) (n := 0xe30)
      (bupd_uninit_ptsTo _ b1d0 hb1d0) k13
  refine reaches_bupd_focus hhi ?_ (hperm := by dsimp only [hdr32]; sep_frame; try exact Entails.rfl)
  refine Reaches.mono_post
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
    (Reaches.mono_pre
      (by
        show _ ⊢ ctx ∗ regsOwn _ ∗ ptsToUninit outPtr 960 ∗
          ptsToU64 (spF + 0x1c8#64) .full e1 ∗
          ptsToUninit spF 0x1c8 ∗ ptsToUninit (spF + 0x1d0#64) 0xe30 ∗
          FrameSavedOwn rb stackNeed ∗ Herr ∗
          (ptsToUninit selfPtr 0x3a0 ∗ m.Heap paAfter saAfter ∗ postRest)
        sep_cancel)
      (states_recv_err_epilogue (F := F) m.Block rb _ stackNeed outPtr e1 err Herr
        hsp hsp_bound hstk rfl rfl hout_al hout_bnd hcode
        (herr_rec (outPtr + 8#64) (add_ofNat_bound (by omega)))))
  refine Entails.trans ?_ (sepExists_intro _ paAfter)
  refine Entails.trans ?_ (sepExists_intro _ saAfter)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_perm)

theorem ekSent_still_0x0b14_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr : BitVec 64)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) {a80Bs a90Bs : List (BitVec 8)}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      EkSentCt1RecvCt2ResOwn (F := F) m.Block ((rb.sp - 0x10a0#64) + 928#64) .full
        (.ok (.stillReceiving s')) ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1432#64) 376 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 504 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2312#64) 376 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2688#64) .full a80Bs ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full a90Bs ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 0x560 ∗
      FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hx20 : r.x20 = (rb.sp - 0x10a0#64) + 1192#64)
    (hx25 : r.x25 = (rb.sp - 0x10a0#64) + 928#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (ha80 : a80Bs.length = 16) (ha90 : a90Bs.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0xb14#64) Pall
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
  rcases bs_words2 ha80 with ⟨a80_0, a80_1, rfl⟩
  rcases bs_words2 hb390 with ⟨b390_0, b390_1, rfl⟩
  have h3a0_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x3a0) (sz := 504)
    (by decide) (by decide) (by decide) (by decide)
  dsimp only [EkSentCt1RecvCt2ResOwn]
  refine reaches_pure_in (DecoderRecvWf s'.receiving_ct2) fun _ => ?_
  refine reaches_reloc_ekSentCt1_words m.Block (spF + 928#64) s' h3a0_al.1
    fun d Hres _ hd_n1 hd_n2 hres_rec => ?_
  have hr : r = { r with sp := spF, x19 := outPtr, x20 := spF + 1192#64, x25 := spF + 928#64 } := by
    cases r; dsimp only at hrsp hx19 hx20 hx25 ⊢; subst hrsp hx19 hx20 hx25; rfl
  rw [hr]
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsTo_sp53_split spF 0#64 sp53),
            Entails.of_eq (ptsTo_words63_off spF 928 1056 1184 1312 d rfl rfl rfl)]
    exact Entails.rfl) ?_
  unfold EpilogueStageOwn
  refine ekSent_b14_to_bc0 r spF outPtr d sp53 w1b8 w1c0 w1c8 (hspF16 := hspF16)
    (hd_n2 := hd_n2) (hcode := hcode) (hk := ?_)
  refine ekSent_bc0_to_c44 r spF outPtr d sp53 w1b0 a80_0 a80_1 (hspF16 := hspF16)
    (hcode := hcode) (hk_done := fun h_eq => False.elim (hd_n1 h_eq)) (hk_still := fun _ => ?_)
  refine reaches_focus_active
    (ctx ∗ regsOwn (regsB30b r spF outPtr d) ∗
     ptsTo (spF + 160#64) .full (sp160B30b d) ∗ ptsTo (spF + 320#64) .full (sp320B30b d) ∗
     ptsToU64 (spF + 440#64) .full d.b1.w2 ∗ ptsToU64 (spF + 456#64) .full d.b0.w2 ∗
     ptsTo (spF + 912#64) .full (leBytes64 b390_0 ++ leBytes64 b390_1) ∗
     ptsTo (spF + 1384#64) .full (ek3a0_s2 d) ∗
     ptsTo (spF + 2688#64) .full (leBytes64 d.w4 ++ leBytes64 d.w5))
    (by sep_frame; try exact Entails.rfl) fun restBg hbg => ?_
  refine reaches_subAtom_in statesRecvAtom ekSentC48SubAtom 0xc48 0 hcode rfl
    ekSentC48SubAtom_ok fun _ _ _ => ?_
  dsimp only [spF, regsB30b, regsB30a, sp160B30b, sp320B30b, ek3a0_s2]
  simp only [List.append_assoc]
  sym_block 22
  have hpc_ad0 : (shiftAtomPl pl statesRecvAtom.id ekSentC48SubAtom.id 0xc48).atomAddr
      ekSentC48SubAtom.id - 376#64 = pl.atomAddr statesRecvAtom.id + 0xad0#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  rw [hpc_ad0]
  refine reaches_subAtom_in statesRecvAtom ekSentAd0SubAtom 0xad0 0 hcode rfl
    ekSentAd0SubAtom_ok fun _ _ _ => ?_
  sym_block 2
  have hpc2ccc : (shiftAtomPl pl statesRecvAtom.id ekSentAd0SubAtom.id 0xad0).atomAddr
      ekSentAd0SubAtom.id + 0x21fc#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc2ccc]
  subst hbg
  refine reaches_refold_b30b spF d (hk := ?_)
  refine reaches_reclaim_sp53 spF
    (h0 := by simp [sp53_s0])
    (h1 := by simp)
    (h2 := by simp) (hk := ?_)
  let q_a80 := d.w5 ++ d.w4
  have hstk_hi : (ptsTo (spF + 928#64) .full d.toBytes ∗
      ptsToUninit (spF + 1432#64) 376 ∗
      ptsToUninit (spF + 1808#64) 504 ∗
      ptsToUninit (spF + 2312#64) 376 ∗
      ptsTo (spF + 2688#64) .full (leBytes64 d.w4 ++ leBytes64 d.w5) ∗
      ptsTo (spF + 2704#64) .full a90Bs ∗
      ptsToUninit (spF + 2720#64) 0x560) ⊢ |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
    have k1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 2720) (n1 := 16) (n2 := 0x560) (n := 1392)
      (bupd_uninit_ptsTo _ a90Bs ha90) (bupd_intro _)
    have k2 := bupd_uninit_join_off spF (o1 := 2688) (o2 := 2704) (n1 := 16) (n2 := 1392) (n := 1408)
      (bupd_uninit_ptsTo _ (leBytes64 d.w4 ++ leBytes64 d.w5) (n := 16) (by simp)) k1
    have k3 := bupd_uninit_join_off spF (o1 := 2312) (o2 := 2688) (n1 := 376) (n2 := 1408) (n := 1784)
      (bupd_intro _) k2
    have k4 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2312) (n1 := 504) (n2 := 1784) (n := 2288)
      (bupd_intro _) k3
    have k5 := bupd_uninit_join_off spF (o1 := 1432) (o2 := 1808) (n1 := 376) (n2 := 2288) (n := 2664)
      (bupd_intro _) k4
    exact bupd_uninit_join_off spF (o1 := 928) (o2 := 1432) (n1 := 504) (n2 := 2664) (n := 0xc60)
      (bupd_uninit_ptsTo _ d.toBytes (by simp)) k5
  refine reaches_bupd_focus hstk_hi ?_ (hperm := by sep_frame; try exact Entails.rfl)
  exact apply_finish_504_none deps rb stackNeed physFloor slotsFloor paAfter saAfter
    outPtr selfPtr 6#64 (.ekSentCt1Received s') d.toBytes Hres b1d0 b1e0 w200 b210
    (by unfold EpilogueStageOwn; set_option linter.unusedSimpArgs false in
        simp only [word128_off16, word128_off16_rest, extract_append64_lo, extract_append64_hi,
          leBytes128_append, leBytes128_append64_simp, List.append_assoc]; sep_cancel)
    hsp hsp_bound hstk hout_al hout_bnd hpa hsa (by simp) hb1d0 hb1e0 hb210
    (build_ekSentCt1_state m.Block outPtr s' d.toBytes Hres hout_bnd hres_rec)
    hcode hven2d5c
    (hpay_eq := by
      dsimp only [epiloguePayload504, epiloguePayload456, Words63.toBytes, Words8.toBytes]
      set_option linter.unusedSimpArgs false in
      simp only [BitVec.or_self, word128_off16, word128_off16_rest,
        Carbon.word128OfBytesLE_leBytes64_append_leBytes64,
        leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc])

theorem ekSent_done_0x0b14_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr : BitVec 64) (dqLog : Dfrac) (logVal : BitVec 64)
    (nhr : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (sec : EpochSecret)
    (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) {a80Bs a90Bs : List (BitVec 8)}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      EkSentCt1RecvCt2ResOwn (F := F) m.Block ((rb.sp - 0x10a0#64) + 928#64) .full
        (.ok (.done (nhr, sec))) ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1432#64) 376 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 504 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2312#64) 376 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2688#64) .full a80Bs ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full a90Bs ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 0x560 ∗
      ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
      FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hx20 : r.x20 = (rb.sp - 0x10a0#64) + 1192#64)
    (hx25 : r.x25 = (rb.sp - 0x10a0#64) + 928#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter)
    (hlog_le : logVal.toNat ≤ 1)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (ha80 : a80Bs.length = 16) (ha90 : a90Bs.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0xb14#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.ok { key := some sec, state := .noHeaderReceived nhr }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗
          (LogFilterOff pl dqLog logVal ∗ postRest))) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  rcases bs_words2 ha80 with ⟨a80_0, a80_1, rfl⟩
  rcases bs_words2 ha90 with ⟨a90_0, a90_1, rfl⟩
  rcases bs_words2 hb1d0 with ⟨b1d0_0, b1d0_1, rfl⟩
  refine reaches_reloc_done_words m.Block (spF + 928#64) nhr sec
    fun d Hnhr Hsec hd_w0 hnhr_rec hsec_rec => ?_
  have hd_n2 : d.b0.w0 ≠ resultErrNicheWord := by rw [hd_w0]; decide
  have hr : r = { r with sp := spF, x19 := outPtr, x20 := spF + 1192#64, x25 := spF + 928#64 } := by
    cases r; dsimp only at hrsp hx19 hx20 hx25 ⊢; subst hrsp hx19 hx20 hx25; rfl
  rw [hr]
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsTo_sp53_split spF 0#64 sp53),
            Entails.of_eq (ptsTo_words63_off spF 928 1056 1184 1312 d rfl rfl rfl)]
    exact Entails.rfl) ?_
  unfold EpilogueStageOwn
  refine ekSent_b14_to_bc0 r spF outPtr d sp53 w1b8 w1c0 w1c8 (hspF16 := hspF16)
    (hd_n2 := hd_n2) (hcode := hcode) (hk := ?_)
  refine ekSent_bc0_to_c44 r spF outPtr d sp53 w1b0 a80_0 a80_1 (hspF16 := hspF16)
    (hcode := hcode) (hk_done := fun _ => ?_) (hk_still := fun h_ne => False.elim (h_ne hd_w0))
  refine reaches_focus_active
    (ctx ∗ regsOwn (regsB30b r spF outPtr d) ∗
     ptsTo (spF + 160#64) .full (sp160B30b d) ∗ ptsTo (spF + 320#64) .full (sp320B30b d) ∗
     ptsToU64 (spF + 432#64) .full d.w1 ∗ ptsToU64 (spF + 448#64) .full d.w0 ∗
     ptsTo (spF + 464#64) .full (leBytes64 b1d0_0 ++ leBytes64 b1d0_1) ∗
     ptsTo (spF + 2688#64) .full (leBytes64 d.w4 ++ leBytes64 d.w5) ∗
     ptsTo (spF + 2704#64) .full (leBytes64 a90_0 ++ leBytes64 a90_1) ∗
     ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
    (by sep_frame; try exact Entails.rfl) fun restBg hbg => ?_
  refine reaches_subAtom_in statesRecvAtom ekSentDonePreSubAtom 0x2a28 0 hcode rfl
    ekSentDonePreSubAtom_ok fun _ _ _ => ?_
  rw [← shiftAtomPl_symAddr_apply pl statesRecvAtom.id ekSentDonePreSubAtom.id 0x2a28 extMaxLogLevelFilterSym]
  dsimp only [spF, regsB30b, regsB30a, sp160B30b, sp320B30b]
  simp only [List.append_assoc]
  sym_block 10
  sym_branch hbr3
  · rw [shiftAtomPl_symAddr_apply]
    have hpc_2b10 : (shiftAtomPl pl statesRecvAtom.id ekSentDonePreSubAtom.id 0x2a28).atomAddr
        ekSentDonePreSubAtom.id + 0xe8#64 = pl.atomAddr statesRecvAtom.id + 0x2b10#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_2b10]
    refine reaches_subAtom_in statesRecvAtom ekSentDonePostSubAtom 0x2b10 0 hcode rfl
      ekSentDonePostSubAtom_ok fun _ _ _ => ?_
    sym_block 17
    have hpc2ccc : (shiftAtomPl pl statesRecvAtom.id ekSentDonePostSubAtom.id 0x2b10).atomAddr
        ekSentDonePostSubAtom.id + 0x1bc#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc2ccc]
    subst hbg
    refine reaches_refold_b30b spF d (hk := ?_)
    refine reaches_reclaim_sp53 spF (h0 := by simp [sp53_s0]) (h1 := by simp)
      (h2 := by simp [leBytes128]) (hk := ?_)
    let q_a80 := d.w5 ++ d.w4
    have hstk_hi : (ptsTo (spF + 928#64) .full d.toBytes ∗
        ptsToUninit (spF + 1432#64) 376 ∗ ptsToUninit (spF + 1808#64) 504 ∗
        ptsToUninit (spF + 2312#64) 376 ∗
        ptsTo (spF + 2688#64) .full (leBytes64 d.w4 ++ leBytes64 d.w5) ∗
        ptsTo (spF + 2704#64) .full (leBytes128 q_a80) ∗
        ptsToUninit (spF + 2720#64) 0x560) ⊢ |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
      have k1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 2720) (n1 := 16) (n2 := 0x560) (n := 1392)
        (bupd_uninit_ptsTo _ (leBytes128 q_a80) (n := 16) rfl) (bupd_intro _)
      have k2 := bupd_uninit_join_off spF (o1 := 2688) (o2 := 2704) (n1 := 16) (n2 := 1392) (n := 1408)
        (bupd_uninit_ptsTo _ (leBytes64 d.w4 ++ leBytes64 d.w5) (n := 16) (by simp)) k1
      have k3 := bupd_uninit_join_off spF (o1 := 2312) (o2 := 2688) (n1 := 376) (n2 := 1408) (n := 1784)
        (bupd_intro _) k2
      have k4 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2312) (n1 := 504) (n2 := 1784) (n := 2288)
        (bupd_intro _) k3
      have k5 := bupd_uninit_join_off spF (o1 := 1432) (o2 := 1808) (n1 := 376) (n2 := 2288) (n := 2664)
        (bupd_intro _) k4
      exact bupd_uninit_join_off spF (o1 := 928) (o2 := 1432) (n1 := 504) (n2 := 2664) (n := 0xc60)
        (bupd_uninit_ptsTo _ d.toBytes (by simp)) k5
    refine reaches_bupd_focus hstk_hi ?_
      (hperm := by dsimp only [q_a80]; sep_frame; try exact Entails.rfl)
    have hlog_restore : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
        LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
    refine Reaches.mono_pre (by sep_rw [hlog_restore]; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by unfold EpilogueStageOwn; sep_cancel)
      (finish_0x2ccc_456_some deps rb _ stackNeed physFloor slotsFloor paAfter saAfter
        outPtr selfPtr nhr sec (nhrPayload456 d)
        (leBytes64 d.w2 ++ (leBytes64 d.w3 ++ (leBytes64 d.w4 ++ leBytes64 d.w5)))
        Hnhr Hsec _ _ _ _ (leBytes128 (d.w5 ++ d.w4)) b1e0 w200 b210 b390
        hsp hsp_bound hstk rfl rfl rfl rfl hout_al hout_bnd hpa hsa
        (by simp) (by simp) hb1e0 hb210 hb390
        (by
          dsimp only [epiloguePayload456, nhrPayload456, Words8.toBytes]
          set_option linter.unusedSimpArgs false in
          simp only [word128_off16, word128_off16_rest,
            Carbon.word128OfBytesLE_leBytes64_append_leBytes64,
            leBytes128_append, leBytes128_append64_simp,
            extract_append64_lo, extract_append64_hi, List.append_assoc])
        (by simp)
        hnhr_rec hsec_rec hcode hven2d5c)
  · obtain ⟨hd_le, _⟩ := logVal_ls2_decide hlog_le
    exfalso; rw [hd_le] at hbr3; cases hbr3

end LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Post
