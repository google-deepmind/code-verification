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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkHdrAux

/-!
# SPQR v1.6.0 `States::recv` `SendEk::HeaderSent` Exit Paths (`StatesRecvArmSendEkHdrExit`)

Greater-epoch `.jump26` drop tail-call (`0x0338..0x0384`) and unchanged-state `376`-byte copy
paths (`0x1af4..0x1ba4 -> 0x1dd8..0x1df4` and `0x1d28..0x1df4`) for `arm_headerSent_ok` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkHdrExit

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit ptsToUninit_add regsOwn StackBelow Reaches
  sepConj_assoc sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro
)
open Carbon.Pure (leBytes128_append leBytes128_eq_append_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (ChunkedHeaderSentOwn dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom StatesRecvResultOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (dropGlueChunkedHeaderSentAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  sp_sub_toNat sp_sub_add_bnd_al8 memcpy_pure
  leBytes128_append64_simp
  reaches_prep_epochOutOfRange_out pack_epochOutOfRange_result reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_veneer_none shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 SavedRegsOwn FrameSavedOwn EpilogueStageOwn
  epilogueStage_reclaim frameSaved_reclaim
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms (
  hdrSentEntrySubAtom hdrSentEntrySubAtom_ok
  hdrSentLtSubAtom hdrSentLtSubAtom_ok
  hdrSentBadTagSubAtom hdrSentBadTagSubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (
  Words53 Words63 bs_words2
  Words53.toBytes_length Words63.toBytes_length
  epiloguePayload456 epiloguePayload504 epiloguePayload880
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux (
  reaches_subAtom_in w8BytesB w63_s0 w63_s1 w63_s2 w63_s3
  extract_append64_lo extract_append64_hi reaches_refold_words63
  sp53_s0 sp53_s1 sp53_s2 reaches_reclaim_sp53
  apply_finish_880_none build_headerSent_state
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkHdrAux (
  word128_off16 apply_drop_tailcall
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  Words53.toBytes_length Words63.toBytes_length

attribute [local irreducible] ChunkedHeaderSentOwn StatesRecvResultOwn

theorem hdrSent_gt_tailcall_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor physAvail slotsAvail : Nat)
    (outPtr selfPtr epMsg : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (selfTail40 : List (BitVec 8))
    {s0 s1 s2 : List (BitVec 8)} {w1b0 w1b8 w1c0 w1c8 : BitVec 64}
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
      ptsToU64 selfPtr .full 4#64 ∗
      ChunkedHeaderSentOwn m.Block (selfPtr + 8#64) .full s ∗
      ptsTo (selfPtr + 888#64) .full selfTail40 ∗
      ptsTo (rb.sp - 0x10a0#64) .full s0 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 160#64) .full s1 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 320#64) .full s2 ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
      FrameSavedOwn rb stackNeed ∗ m.Heap physAvail slotsAvail ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed) (hdrop_sn : deps.dropHeaderSentSN ≤ stackNeed - 0x10a0)
    (hpa : physFloor ≤ physAvail) (hsa : slotsFloor ≤ slotsAvail)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (htail : selfTail40.length = 40)
    (hs0 : s0.length = 160) (hs1 : s1.length = 160) (hs2 : s2.length = 112)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven384 : pl.veneerAt statesRecvAtom.id 0x384 = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx8 : r.x8 = selfPtr + 8#64 := by rfl)
    (hx9 : r.x9 = 1#64 := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hx24 : r.x24 = epMsg := by rfl) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x0338#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.error (.err (.epochOutOfRange epMsg))) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have hal_saved : (spF + 0x1000#64).toNat % 8 = 0 ∧
      (spF + 0x1000#64).toNat + 0xa0 ≤ 2 ^ 64 ∧ (spF + 0x1000#64).toNat % 16 = 0 := by
    have hb := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x1000) (sz := 0xa0)
      (by decide) (by decide) (by decide) (by decide)
    have hsub_sp := sp_sub_toNat (sp := rb.sp) (frame := 0x10a0) hsp_bound (by decide)
    have h4096 : (0x1000#64 : BitVec 64).toNat = 4096 := rfl
    have hlt : spF.toNat + 4096 < 2 ^ 64 := by rw [hsub_sp]; have := rb.sp.isLt; omega
    have hadd16 : (spF + 0x1000#64).toNat % 16 = 0 := by
      rw [BitVec.toNat_add, h4096, Nat.mod_eq_of_lt hlt, hsub_sp]; omega
    exact ⟨hb.2, hb.1, hadd16⟩
  refine reaches_reclaim_sp53 spF (h0 := hs0) (h1 := hs1) (h2 := hs2) (hk := ?_)
  have hstk_all : (ptsToUninit spF 0x1b0 ∗
      EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit (spF + 0x3a0#64) 0x370 ∗ ptsToUninit (spF + 0x710#64) 0x380 ∗
      ptsToUninit (spF + 0xa90#64) 0x570) ⊢ |==> ptsToUninit spF 0x1000 := by
    have h1 := bupd_uninit_join_off spF (o1 := 0x710) (o2 := 0xa90) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
      (bupd_intro _) (bupd_intro _)
    have h2 := bupd_uninit_join_off spF (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 0x8f0) (n := 0xc60)
      (bupd_intro _) h1
    have h3 := bupd_uninit_join_off spF (o1 := 0x1b0) (o2 := 0x3a0) (n1 := 0x1f0) (n2 := 0xc60) (n := 0xe50)
      (epilogueStage_reclaim spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 hb1d0 hb1e0 hb210 hb390) h2
    exact bupd_uninit_join_zero spF (n1 := 0x1b0) (n2 := 0xe50) (n := 0x1000) (bupd_intro _) h3
  refine reaches_bupd_focus hstk_all ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (bupd_uninit_u64 selfPtr 4#64) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (bupd_uninit_ptsTo (selfPtr + 888#64) selfTail40 htail) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_prep_epochOutOfRange_out outPtr fun pad7 pad8 tail928 hp7 hp8 ht928 => ?_
  have hr : r = { r with
      sp := spF, x8 := selfPtr + 8#64, x9 := 1#64, x19 := outPtr, x24 := epMsg } := by
    cases r; dsimp only at hrsp hx8 hx9 hx19 hx24 ⊢; subst hrsp hx8 hx9 hx19 hx24; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom hdrSentEntrySubAtom 0x2ac 0x8c hcode rfl
    hdrSentEntrySubAtom_ok fun _ _ _ => ?_
  have hven384Sub : (shiftAtomPl pl statesRecvAtom.id hdrSentEntrySubAtom.id 0x2ac).veneerAt
      hdrSentEntrySubAtom.id 0xd8 = none := shiftAtomPl_veneer_none rfl hven384
  dsimp only [spF] at hal_saved ⊢
  unfold FrameSavedOwn SavedRegsOwn
  sym_steps 19
  sym_step
  have hpc_drop : (shiftAtomPl pl statesRecvAtom.id hdrSentEntrySubAtom.id 0x2ac).atomAddr
      dropGlueChunkedHeaderSentAtom.id = pl.atomAddr dropGlueChunkedHeaderSentAtom.id :=
    shiftAtomPl_atomAddr_ne pl statesRecvAtom.id hdrSentEntrySubAtom.id
      dropGlueChunkedHeaderSentAtom.id 0x2ac (by decide)
  rw [hpc_drop]
  refine reaches_bupd_focus (frameSaved_reclaim rb stackNeed hsp_bound hstk) ?_
    (hperm := by unfold FrameSavedOwn SavedRegsOwn; sep_frame; try exact Entails.rfl)
  have hout_pack := pack_epochOutOfRange_result (F := F) m.Block outPtr epMsg pad7 pad8 tail928
    hout_bnd hp7 hp8 ht928
  refine Reaches.mono_pre (by sep_rw [hout_pack]; exact Entails.rfl) ?_
  have hself8_bnd : (selfPtr + 8#64).toNat + 0x370 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  have hneed : deps.dropHeaderSentSN ≤ stackNeed := by omega
  have hself_merge : (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) 0x370 ∗
      ptsToUninit (selfPtr + 888#64) 40) = ptsToUninit selfPtr 0x3a0 := by
    have h2 : (ptsToUninit (selfPtr + 8#64) 880 ∗ ptsToUninit ((selfPtr + 8#64) + 880#64) 40) =
        ptsToUninit (selfPtr + 8#64) 920 := (ptsToUninit_add (by decide)).symm
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h2
    rw [h2]
    exact (ptsToUninit_add (by decide)).symm
  exact apply_drop_tailcall
    (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange epMsg))) ∗
      ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 888#64) 40 ∗ postRest)
    (ChunkedHeaderSentOwn m.Block (selfPtr + 8#64) .full s ∗ m.Heap physAvail slotsAvail ∗
      StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange epMsg))) ∗
      ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 888#64) 40 ∗ postRest)
    (deps.drop_chunked_header_sent_ok (selfPtr + 8#64) s physAvail slotsAvail)
    (by sep_cancel) hsp hneed
    (by
      dsimp only [dropGlueSpec]
      simp only [sepConj_assoc]
      exact pure_sepConj_intro_left ⟨trivial, hself8_bnd⟩ (by sep_perm))
    (fun _ _ => by
      dsimp only [dropGlueSpec]
      rw [sepExists_sepConj_left]
      apply sepExists_elim; intro paAfter
      simp only [sepConj_assoc]
      apply pure_sepConj_elim_left; intro hpaAfter
      refine Entails.trans ?_ (sepExists_intro _ paAfter)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      refine pure_sepConj_intro_left ⟨Nat.le_trans hpa hpaAfter, hsa⟩ ?_
      refine Entails.trans (by sep_perm : _ ⊢
        StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange epMsg))) ∗
        (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) 0x370 ∗ ptsToUninit (selfPtr + 888#64) 40) ∗
        m.Heap paAfter slotsAvail ∗ postRest) ?_
      rw [hself_merge]; exact Entails.rfl)

private def copyS0 (u0 u1 u2 u3 u4 w28 : BitVec 64)
    (q7 q6 q5 q4 q3 q2 q1 : BitVec 128) : List (BitVec 8) :=
  leBytes64 u0 ++ (leBytes64 u1 ++ (leBytes64 u2 ++ (leBytes64 u3 ++ (leBytes64 u4 ++
    (leBytes64 w28 ++ (leBytes128 q7 ++ (leBytes128 q6 ++ (leBytes128 q5 ++
      (leBytes128 q4 ++ (leBytes128 q3 ++ (leBytes128 q2 ++ leBytes128 q1)))))))))))

private def copyS1 (q31 q30 q29 q28 q27 q26 q25 q16 q24 q23 : BitVec 128) : List (BitVec 8) :=
  leBytes128 q31 ++ (leBytes128 q30 ++ (leBytes128 q29 ++ (leBytes128 q28 ++
    (leBytes128 q27 ++ (leBytes128 q26 ++ (leBytes128 q25 ++
      (leBytes128 q16 ++ (leBytes128 q24 ++ leBytes128 q23))))))))

private def copyS2 (q22 q21 q20 q19 q18 q17 q1a0 : BitVec 128) : List (BitVec 8) :=
  leBytes128 q22 ++ (leBytes128 q21 ++ (leBytes128 q20 ++
    (leBytes128 q19 ++ (leBytes128 q18 ++ (leBytes128 q17 ++ leBytes128 q1a0)))))

private theorem hdrSent_copy376_post_1dd8_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor physAvail slotsAvail : Nat)
    (outPtr selfPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (c : Words63) (hdrHi : List (BitVec 8)) (Hhdr : SepProp)
    {u0 u1 u2 u3 u4 w28 : BitVec 64}
    {q7 q6 q5 q4 q3 q2 q1 q31 q30 q29 q28 q27 q26 q25 q16 q24 q23 : BitVec 128}
    {q22 q21 q20 q19 q18 q17 q1a0 q390 : BitVec 128}
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64}
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64)
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗ Hhdr ∗
      ptsTo (rb.sp - 0x10a0#64) .full (copyS0 u0 u1 u2 u3 u4 w28 q7 q6 q5 q4 q3 q2 q1) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 160#64) .full (copyS1 q31 q30 q29 q28 q27 q26 q25 q16 q24 q23) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 320#64) .full (copyS2 q22 q21 q20 q19 q18 q17 q1a0) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 hdrHi (leBytes128 q390) ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
      FrameSavedOwn rb stackNeed ∗ m.Heap physAvail slotsAvail ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hpa : physFloor ≤ physAvail) (hsa : slotsFloor ≤ slotsAvail)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hhi : hdrHi.length = 376)
    (hself_rec : ∀ dst, dst.toNat + 0x370 ≤ 2 ^ 64 →
      (ptsTo dst .full (c.toBytes ++ hdrHi) ∗ Hhdr) ⊢ ChunkedHeaderSentOwn m.Block dst .full s)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx12 : r.x12 = outPtr + 0x108#64 := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hx21 : r.x21 = 4#64 := by rfl)
    (hx22 : r.x22 = vecNoneNicheWord := by rfl)
    (hpay_eq :
      epiloguePayload880
        { r with
          x20 := r.x27, x26 := w28, x28 := r.x26,
          simd := { r.simd with
            v3 := q1a0, v9 := q1, v10 := q2, v11 := q3, v12 := q4, v13 := q5 } }
        w1b0 w1b8 w1c0 w1c8 hdrHi (leBytes128 q390) =
      c.toBytes ++ hdrHi) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1dd8#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := .headerSent s }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have hr : r = { r with
      sp := spF, x12 := outPtr + 0x108#64, x19 := outPtr, x21 := 4#64, x22 := vecNoneNicheWord } := by
    cases r; dsimp only at hrsp hx12 hx19 hx21 hx22 ⊢; subst hrsp hx12 hx19 hx21 hx22; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom hdrSentBadTagSubAtom 0x1d28 0xb0 hcode rfl
    hdrSentBadTagSubAtom_ok fun _ _ _ => ?_
  dsimp only [spF, copyS0, copyS2]
  sym_block 8
  have hpc2ccc : (shiftAtomPl pl statesRecvAtom.id hdrSentBadTagSubAtom.id 0x1d28).atomAddr
      hdrSentBadTagSubAtom.id + 0xfa4#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc2ccc]
  refine reaches_reclaim_sp53 spF
    (h0 := by simp [leBytes128]) (h1 := by simp [copyS1, leBytes128]) (h2 := by simp [leBytes128]) (hk := ?_)
  have hstk_hi : (ptsToUninit (spF + 0x3a0#64) 0x370 ∗ ptsToUninit (spF + 0x710#64) 0x380 ∗
      ptsToUninit (spF + 0xa90#64) 0x570) ⊢ |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
    have h1 := bupd_uninit_join_off spF (o1 := 0x710) (o2 := 0xa90) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
      (bupd_intro _) (bupd_intro _)
    exact bupd_uninit_join_off spF (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 0x8f0) (n := 0xc60)
      (bupd_intro _) h1
  refine reaches_bupd_focus hstk_hi ?_ (hperm := by sep_frame; try exact Entails.rfl)
  exact apply_finish_880_none deps rb stackNeed physFloor slotsFloor physAvail slotsAvail
    outPtr selfPtr 4#64 (.headerSent s) (c.toBytes ++ hdrHi) Hhdr b1d0 b1e0 w200 hdrHi
    (by unfold EpilogueStageOwn; sep_cancel)
    hsp hsp_bound hstk hout_al hout_bnd hpa hsa (by simp [hhi]) hb1d0 hb1e0 hhi
    (build_headerSent_state m.Block outPtr s (c.toBytes ++ hdrHi) Hhdr hout_bnd hself_rec)
    hcode hven2d5c
    (hpay_eq := by
      dsimp only [epiloguePayload880, epiloguePayload504, epiloguePayload456] at hpay_eq ⊢
      set_option linter.unusedSimpArgs false in
      simp only [word128_off16, leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc] at hpay_eq ⊢
      exact hpay_eq)

theorem hdrSent_copy376_lt_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor physAvail slotsAvail : Nat)
    (outPtr selfPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (c : Words63) (hdrHi selfTail40 : List (BitVec 8)) (Hhdr : SepProp) (sp53 : Words53)
    {w28 w1b0 w1b8 w1c0 w1c8 : BitVec 64} {q1a0 : BitVec 128}
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
      ptsToU64 selfPtr .full 4#64 ∗
      ptsTo (selfPtr + 8#64) .full (w63_s0 c) ∗
      ptsTo (selfPtr + 136#64) .full (w63_s1 c) ∗
      ptsTo (selfPtr + 264#64) .full (w63_s2 c) ∗
      ptsTo (selfPtr + 392#64) .full (w63_s3 c) ∗
      ptsTo (selfPtr + 512#64) .full hdrHi ∗ Hhdr ∗
      ptsTo (selfPtr + 888#64) .full selfTail40 ∗
      ptsTo (rb.sp - 0x10a0#64) .full
        (sp53_s0 0#64 { sp53 with b0 := { sp53.b0 with w4 := w28 } }) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 160#64) .full (sp53_s1 sp53) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 320#64) .full
        (leBytes64 sp53.b4.w7 ++ (w8BytesB sp53.b5 ++
          (leBytes64 sp53.w0 ++ (leBytes64 sp53.w1 ++ (leBytes64 sp53.w2 ++ leBytes128 q1a0))))) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
      FrameSavedOwn rb stackNeed ∗ m.Heap physAvail slotsAvail ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hpa : physFloor ≤ physAvail) (hsa : slotsFloor ≤ slotsAvail)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hhi : hdrHi.length = 376) (htail : selfTail40.length = 40)
    (hself_rec : ∀ dst, dst.toNat + 0x370 ≤ 2 ^ 64 →
      (ptsTo dst .full (c.toBytes ++ hdrHi) ∗ Hhdr) ⊢ ChunkedHeaderSentOwn m.Block dst .full s)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven1b58 : pl.veneerAt statesRecvAtom.id 0x1b58 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx1 : r.x1 = selfPtr := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hpay_pre :
      epiloguePayload880
        { rb with
          x2 := r.x15, x14 := r.x10, x15 := r.x11, x16 := r.x12, x17 := r.x13,
          x18 := r.x14, x20 := r.x27, x26 := w28, x28 := r.x26,
          simd := { rb.simd with
            v2 := r.simd.v27, v3 := q1a0, v8 := r.simd.v16, v9 := r.simd.v1,
            v10 := r.simd.v2, v11 := r.simd.v3, v12 := r.simd.v4, v13 := r.simd.v5,
            v14 := r.simd.v6, v15 := r.simd.v7, v16 := r.simd.v21, v17 := r.simd.v23,
            v18 := r.simd.v25, v19 := r.simd.v28, v20 := r.simd.v17, v21 := r.simd.v18,
            v22 := r.simd.v19, v23 := r.simd.v20, v26 := r.simd.v22, v27 := r.simd.v24,
            v28 := r.simd.v26, v29 := r.simd.v29, v30 := r.simd.v30, v31 := r.simd.v31 } }
        w1b0 w1b8 w1c0 w1c8 hdrHi (leBytes128 (c.w5 ++ c.w4)) =
      c.toBytes ++ hdrHi) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1af4#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := .headerSent s }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  rcases bs_words2 hb390 with ⟨b390_0, b390_1, rfl⟩
  have hr : r = { r with sp := spF, x1 := selfPtr, x19 := outPtr } := by
    cases r; dsimp only at hrsp hx1 hx19 ⊢; subst hrsp hx1 hx19; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom hdrSentLtSubAtom 0x1af4 0 hcode rfl
    hdrSentLtSubAtom_ok fun _ liftSym _ => ?_
  have hven1b58Sub : (shiftAtomPl pl statesRecvAtom.id hdrSentLtSubAtom.id 0x1af4).veneerAt
      hdrSentLtSubAtom.id 0x64 = none := shiftAtomPl_veneer_none rfl hven1b58
  unfold EpilogueStageOwn
  refine reaches_bupd_focus (bupd_uninit_ptsTo (spF + 0x210#64) b210 hb210) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre (by
    sep_perm : _ ⊢
      CodeAtomLoaded hdrSentLtSubAtom (shiftAtomPl pl statesRecvAtom.id hdrSentLtSubAtom.id 0x1af4) ∗
      regsOwn { r with sp := spF, x1 := selfPtr, x19 := outPtr } ∗
      ptsTo (selfPtr + 392#64) .full (w63_s3 c) ∗
      ptsTo spF .full (sp53_s0 0#64 { sp53 with b0 := { sp53.b0 with w4 := w28 } }) ∗
      ptsTo (spF + 160#64) .full (sp53_s1 sp53) ∗
      ptsTo (spF + 320#64) .full (leBytes64 sp53.b4.w7 ++ (w8BytesB sp53.b5 ++
        (leBytes64 sp53.w0 ++ (leBytes64 sp53.w1 ++ (leBytes64 sp53.w2 ++ leBytes128 q1a0))))) ∗
      ptsTo (spF + 0x390#64) .full (leBytes64 b390_0 ++ leBytes64 b390_1) ∗
      (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 4#64 ∗
        ptsTo (selfPtr + 8#64) .full (w63_s0 c) ∗
        ptsTo (selfPtr + 136#64) .full (w63_s1 c) ∗
        ptsTo (selfPtr + 264#64) .full (w63_s2 c) ∗
        ptsTo (selfPtr + 512#64) .full hdrHi ∗ Hhdr ∗
        ptsTo (selfPtr + 888#64) .full selfTail40 ∗
        ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
        ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
        ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
        ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
        ptsToUninit (spF + 0x210#64) 376 ∗ ptsToUninit (spF + 0x388#64) 8 ∗
        ptsToUninit (spF + 0x3a0#64) 0x370 ∗ ptsToUninit (spF + 0x710#64) 0x380 ∗
        ptsToUninit (spF + 0xa90#64) 0x570 ∗ FrameSavedOwn rb stackNeed ∗
        m.Heap physAvail slotsAvail ∗ postRest)) ?_
  generalize hbg :
    (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 4#64 ∗
      ptsTo (selfPtr + 8#64) .full (w63_s0 c) ∗
      ptsTo (selfPtr + 136#64) .full (w63_s1 c) ∗
      ptsTo (selfPtr + 264#64) .full (w63_s2 c) ∗
      ptsTo (selfPtr + 512#64) .full hdrHi ∗ Hhdr ∗
      ptsTo (selfPtr + 888#64) .full selfTail40 ∗
      ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
      ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
      ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
      ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
      ptsToUninit (spF + 0x210#64) 376 ∗ ptsToUninit (spF + 0x388#64) 8 ∗
      ptsToUninit (spF + 0x3a0#64) 0x370 ∗ ptsToUninit (spF + 0x710#64) 0x380 ∗
      ptsToUninit (spF + 0xa90#64) 0x570 ∗ FrameSavedOwn rb stackNeed ∗
      m.Heap physAvail slotsAvail ∗ postRest) = restBg
  dsimp only [spF, w63_s3, sp53_s0, sp53_s1, w8BytesB]
  simp only [List.append_assoc]
  sym_block 25
  subst hbg
  have h210_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x210) (sz := 376)
    (by decide) (by decide) (by decide) (by decide)
  have h512_bnd : (selfPtr + 512#64).toNat + 376 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  obtain ⟨hmp1, hmp2, hmp3⟩ := memcpy_pure hdrHi ((rb.sp - 0x10a0#64) + 528#64)
    (selfPtr + 512#64) 376#64 376 (by decide) hhi h210_al.1 h512_bnd
  have hmc_sn : 0 ≤ stackNeed - 4256 := Nat.zero_le _
  unfold FrameSavedOwn
  sym_call (liftSym (deps.memcpy_ok .full hdrHi))
  refine reaches_refold_words63 selfPtr 8 136 264 392 c rfl rfl rfl (hk := ?_)
  have hself_free : (ptsToU64 selfPtr .full 4#64 ∗ ptsTo (selfPtr + 8#64) .full c.toBytes ∗
      ptsTo (selfPtr + 512#64) .full hdrHi ∗ ptsTo (selfPtr + 888#64) .full selfTail40) ⊢
      |==> ptsToUninit selfPtr 0x3a0 := by
    have h1 := bupd_uninit_join_off selfPtr (o1 := 512) (o2 := 888) (n1 := 376) (n2 := 40) (n := 416)
      (bupd_uninit_ptsTo _ hdrHi hhi) (bupd_uninit_ptsTo _ selfTail40 htail)
    have h2 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 512) (n1 := 504) (n2 := 416) (n := 920)
      (bupd_uninit_ptsTo _ c.toBytes (by simp)) h1
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 0x3a0) (bupd_uninit_u64 _ _) h2
  refine reaches_bupd_focus hself_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
  sym_block 19
  have hpc1dd8 : (shiftAtomPl pl statesRecvAtom.id hdrSentLtSubAtom.id 0x1af4).atomAddr
      hdrSentLtSubAtom.id + 0x2e4#64 = pl.atomAddr statesRecvAtom.id + 0x1dd8#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc1dd8]
  exact hdrSent_copy376_post_1dd8_ok deps rb stackNeed physFloor slotsFloor physAvail slotsAvail
    outPtr selfPtr s c hdrHi Hhdr b1d0 b1e0 w200
    (by
      dsimp only [spF, copyS0, copyS1, copyS2]
      (try simp only [List.append_assoc])
      simp only [(fun q xs => (List.append_assoc (leBytes64 (BitVec.extractLsb' 0 64 q)) (leBytes64 (BitVec.extractLsb' 64 64 q)) xs).symm :
          ∀ (q : BitVec 128) (xs : List (BitVec 8)), leBytes64 (BitVec.extractLsb' 0 64 q) ++ (leBytes64 (BitVec.extractLsb' 64 64 q) ++ xs) = leBytes128 q ++ xs)]
      unfold EpilogueStageOwn FrameSavedOwn; sep_cancel)
    hsp hsp_bound hstk hpa hsa hout_al hout_bnd hhi hself_rec hb1d0 hb1e0 hcode hven2d5c
    (hpay_eq := by
      dsimp only [epiloguePayload880, epiloguePayload504, epiloguePayload456] at hpay_pre ⊢
      set_option linter.unusedSimpArgs false in
      simp only [word128_off16, leBytes128_append, leBytes128_eq_append_leBytes64,
        leBytes128_append64_simp, extract_append64_lo, extract_append64_hi,
        List.append_assoc] at hpay_pre ⊢
      exact hpay_pre)

theorem hdrSent_copy376_badtag_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor physAvail slotsAvail : Nat)
    (outPtr selfPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (c : Words63) (hdrHi selfTail40 : List (BitVec 8)) (Hhdr : SepProp) (sp53 : Words53)
    {w28 w1b0 w1b8 w1c0 w1c8 : BitVec 64} {q1a0 : BitVec 128}
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
      ptsToU64 selfPtr .full 4#64 ∗
      ptsTo (selfPtr + 8#64) .full (w63_s0 c) ∗
      ptsTo (selfPtr + 136#64) .full (w63_s1 c) ∗
      ptsTo (selfPtr + 264#64) .full (w63_s2 c) ∗
      ptsTo (selfPtr + 392#64) .full (w63_s3 c) ∗
      ptsTo (selfPtr + 512#64) .full hdrHi ∗ Hhdr ∗
      ptsTo (selfPtr + 888#64) .full selfTail40 ∗
      ptsTo (rb.sp - 0x10a0#64) .full
        (sp53_s0 0#64 { sp53 with b0 := { sp53.b0 with w4 := w28 } }) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 160#64) .full (sp53_s1 sp53) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 320#64) .full
        (leBytes64 sp53.b4.w7 ++ (w8BytesB sp53.b5 ++
          (leBytes64 sp53.w0 ++ (leBytes64 sp53.w1 ++ (leBytes64 sp53.w2 ++ leBytes128 q1a0))))) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
      FrameSavedOwn rb stackNeed ∗ m.Heap physAvail slotsAvail ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hpa : physFloor ≤ physAvail) (hsa : slotsFloor ≤ slotsAvail)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hhi : hdrHi.length = 376) (htail : selfTail40.length = 40)
    (hself_rec : ∀ dst, dst.toNat + 0x370 ≤ 2 ^ 64 →
      (ptsTo dst .full (c.toBytes ++ hdrHi) ∗ Hhdr) ⊢ ChunkedHeaderSentOwn m.Block dst .full s)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven1d8c : pl.veneerAt statesRecvAtom.id 0x1d8c = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx1 : r.x1 = selfPtr := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hpay_pre :
      epiloguePayload880
        { rb with
          x2 := r.x15, x14 := r.x10, x15 := r.x11, x16 := r.x12, x17 := r.x13,
          x18 := r.x14, x20 := r.x27, x26 := w28, x28 := r.x26,
          simd := { rb.simd with
            v2 := r.simd.v27, v3 := q1a0, v8 := r.simd.v16, v9 := r.simd.v1,
            v10 := r.simd.v2, v11 := r.simd.v3, v12 := r.simd.v4, v13 := r.simd.v5,
            v14 := r.simd.v6, v15 := r.simd.v7, v16 := r.simd.v21, v17 := r.simd.v23,
            v18 := r.simd.v25, v19 := r.simd.v28, v20 := r.simd.v17, v21 := r.simd.v18,
            v22 := r.simd.v19, v23 := r.simd.v20, v26 := r.simd.v22, v27 := r.simd.v24,
            v28 := r.simd.v26, v29 := r.simd.v29, v30 := r.simd.v30, v31 := r.simd.v31 } }
        w1b0 w1b8 w1c0 w1c8 hdrHi (leBytes128 (c.w5 ++ c.w4)) =
      c.toBytes ++ hdrHi) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1d28#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := .headerSent s }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  rcases bs_words2 hb390 with ⟨b390_0, b390_1, rfl⟩
  have hr : r = { r with sp := spF, x1 := selfPtr, x19 := outPtr } := by
    cases r; dsimp only at hrsp hx1 hx19 ⊢; subst hrsp hx1 hx19; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom hdrSentBadTagSubAtom 0x1d28 0 hcode rfl
    hdrSentBadTagSubAtom_ok fun _ liftSym _ => ?_
  have hven1d8cSub : (shiftAtomPl pl statesRecvAtom.id hdrSentBadTagSubAtom.id 0x1d28).veneerAt
      hdrSentBadTagSubAtom.id 0x64 = none := shiftAtomPl_veneer_none rfl hven1d8c
  unfold EpilogueStageOwn
  refine reaches_bupd_focus (bupd_uninit_ptsTo (spF + 0x210#64) b210 hb210) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre (by
    sep_perm : _ ⊢
      CodeAtomLoaded hdrSentBadTagSubAtom (shiftAtomPl pl statesRecvAtom.id hdrSentBadTagSubAtom.id 0x1d28) ∗
      regsOwn { r with sp := spF, x1 := selfPtr, x19 := outPtr } ∗
      ptsTo (selfPtr + 392#64) .full (w63_s3 c) ∗
      ptsTo spF .full (sp53_s0 0#64 { sp53 with b0 := { sp53.b0 with w4 := w28 } }) ∗
      ptsTo (spF + 160#64) .full (sp53_s1 sp53) ∗
      ptsTo (spF + 320#64) .full (leBytes64 sp53.b4.w7 ++ (w8BytesB sp53.b5 ++
        (leBytes64 sp53.w0 ++ (leBytes64 sp53.w1 ++ (leBytes64 sp53.w2 ++ leBytes128 q1a0))))) ∗
      ptsTo (spF + 0x390#64) .full (leBytes64 b390_0 ++ leBytes64 b390_1) ∗
      (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 4#64 ∗
        ptsTo (selfPtr + 8#64) .full (w63_s0 c) ∗
        ptsTo (selfPtr + 136#64) .full (w63_s1 c) ∗
        ptsTo (selfPtr + 264#64) .full (w63_s2 c) ∗
        ptsTo (selfPtr + 512#64) .full hdrHi ∗ Hhdr ∗
        ptsTo (selfPtr + 888#64) .full selfTail40 ∗
        ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
        ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
        ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
        ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
        ptsToUninit (spF + 0x210#64) 376 ∗ ptsToUninit (spF + 0x388#64) 8 ∗
        ptsToUninit (spF + 0x3a0#64) 0x370 ∗ ptsToUninit (spF + 0x710#64) 0x380 ∗
        ptsToUninit (spF + 0xa90#64) 0x570 ∗ FrameSavedOwn rb stackNeed ∗
        m.Heap physAvail slotsAvail ∗ postRest)) ?_
  generalize hbg :
    (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 4#64 ∗
      ptsTo (selfPtr + 8#64) .full (w63_s0 c) ∗
      ptsTo (selfPtr + 136#64) .full (w63_s1 c) ∗
      ptsTo (selfPtr + 264#64) .full (w63_s2 c) ∗
      ptsTo (selfPtr + 512#64) .full hdrHi ∗ Hhdr ∗
      ptsTo (selfPtr + 888#64) .full selfTail40 ∗
      ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
      ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
      ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
      ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
      ptsToUninit (spF + 0x210#64) 376 ∗ ptsToUninit (spF + 0x388#64) 8 ∗
      ptsToUninit (spF + 0x3a0#64) 0x370 ∗ ptsToUninit (spF + 0x710#64) 0x380 ∗
      ptsToUninit (spF + 0xa90#64) 0x570 ∗ FrameSavedOwn rb stackNeed ∗
      m.Heap physAvail slotsAvail ∗ postRest) = restBg
  dsimp only [spF, w63_s3, sp53_s0, sp53_s1, w8BytesB]
  simp only [List.append_assoc]
  sym_block 25
  subst hbg
  have h210_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x210) (sz := 376)
    (by decide) (by decide) (by decide) (by decide)
  have h512_bnd : (selfPtr + 512#64).toNat + 376 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  obtain ⟨hmp1, hmp2, hmp3⟩ := memcpy_pure hdrHi ((rb.sp - 0x10a0#64) + 528#64)
    (selfPtr + 512#64) 376#64 376 (by decide) hhi h210_al.1 h512_bnd
  have hmc_sn : 0 ≤ stackNeed - 4256 := Nat.zero_le _
  unfold FrameSavedOwn
  sym_call (liftSym (deps.memcpy_ok .full hdrHi))
  refine reaches_refold_words63 selfPtr 8 136 264 392 c rfl rfl rfl (hk := ?_)
  have hself_free : (ptsToU64 selfPtr .full 4#64 ∗ ptsTo (selfPtr + 8#64) .full c.toBytes ∗
      ptsTo (selfPtr + 512#64) .full hdrHi ∗ ptsTo (selfPtr + 888#64) .full selfTail40) ⊢
      |==> ptsToUninit selfPtr 0x3a0 := by
    have h1 := bupd_uninit_join_off selfPtr (o1 := 512) (o2 := 888) (n1 := 376) (n2 := 40) (n := 416)
      (bupd_uninit_ptsTo _ hdrHi hhi) (bupd_uninit_ptsTo _ selfTail40 htail)
    have h2 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 512) (n1 := 504) (n2 := 416) (n := 920)
      (bupd_uninit_ptsTo _ c.toBytes (by simp)) h1
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 0x3a0) (bupd_uninit_u64 _ _) h2
  refine reaches_bupd_focus hself_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
  sym_block 18
  have hpc1dd8 : (shiftAtomPl pl statesRecvAtom.id hdrSentBadTagSubAtom.id 0x1d28).atomAddr
      hdrSentBadTagSubAtom.id + 0xb0#64 = pl.atomAddr statesRecvAtom.id + 0x1dd8#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc1dd8]
  exact hdrSent_copy376_post_1dd8_ok deps rb stackNeed physFloor slotsFloor physAvail slotsAvail
    outPtr selfPtr s c hdrHi Hhdr b1d0 b1e0 w200
    (by
      dsimp only [spF, copyS0, copyS1, copyS2]
      (try simp only [List.append_assoc])
      simp only [(fun q xs => (List.append_assoc (leBytes64 (BitVec.extractLsb' 0 64 q)) (leBytes64 (BitVec.extractLsb' 64 64 q)) xs).symm :
          ∀ (q : BitVec 128) (xs : List (BitVec 8)), leBytes64 (BitVec.extractLsb' 0 64 q) ++ (leBytes64 (BitVec.extractLsb' 64 64 q) ++ xs) = leBytes128 q ++ xs)]
      unfold EpilogueStageOwn FrameSavedOwn; sep_cancel)
    hsp hsp_bound hstk hpa hsa hout_al hout_bnd hhi hself_rec hb1d0 hb1e0 hcode hven2d5c
    (hpay_eq := by
      dsimp only [epiloguePayload880, epiloguePayload504, epiloguePayload456] at hpay_pre ⊢
      set_option linter.unusedSimpArgs false in
      simp only [word128_off16, leBytes128_append, leBytes128_eq_append_leBytes64,
        leBytes128_append64_simp, extract_append64_lo, extract_append64_hi,
        List.append_assoc] at hpay_pre ⊢
      exact hpay_pre)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkHdrExit
