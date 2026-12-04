/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec

/-!
# SPQR v1.6.0 `V1State::merge` Leaf & `drop_glue` Error-Cleanup Helpers (`ProtoMergeV1DropLeaf`)

Proves `0-sorry` symbolic execution lemmas for 7 error-cleanup paths inside `mergeV1StateAtom`:
`0x364` (`EkSentCt1Received`), `0x468` (`HeaderSent`), `0x668` (`Ct1Received` / `KeysSampled` ICF),
`0x6ac` (`NoHeaderReceived`), `0x6fc` (`HeaderReceived`), and `0x7ec` (`EkReceivedCt1Sampled`), for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropLeaf

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches ptsTo ptsToU64 ptsToUninit regsOwn
  ptsTo_append ptsToUninit_merge_step
  sepConj_assoc bupd_mono bupd_trans length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (DecodeErr mergeMessage)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  OptUnchunkedCt1SentEkReceivedPBOwn UnchunkedCt1SentEkReceivedPBOwn
  ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedEkReceivedCt1SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeV1StateAtom
  prostErrStepPhys prostErrStepSlots mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (chunkedKeysSampled_eq_ct1Received)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (V1MergeDepsU drop_no_refund_u_ok
  SimdPreserved SavedFrameV1 v1_sp_bounds v1Post v1_join_a8c_err)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec (
  bupd_frame_right bupd_frame_left
  u64_to_uninit niche_none_to_uninit polyEncoderPBOwn_peek_word0 unchunkedCSER_peek_word0)

/-! ## 1. Stack Re-Merging & Byte-Word Splitting Helpers -/

private theorem merge_slot_2d0 (sp : BitVec 64) (sz tailSz : Nat) (w : BitVec 64)
    (_hb : sp.toNat + 0x2d0 ≤ 2 ^ 64) (hsum : 0xf0 + sz + 8 + tailSz = 0x2d0) :
    (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) sz ∗
     ptsToU64 (sp + BitVec.ofNat 64 (0xf0 + sz)) .full w ∗
     ptsToUninit (sp + BitVec.ofNat 64 (0xf0 + sz + 8)) tailSz) ⊢
      |==> ptsToUninit sp 0x2d0 := by
  have m0 := ptsToUninit_merge_step (base := sp) (m := 0xf0) (n := sz) (by omega)
  have m1 := ptsToUninit_merge_step (base := sp) (m := 0xf0 + sz) (n := 8) (by omega)
  have m2 := ptsToUninit_merge_step (base := sp) (m := 0xf0 + sz + 8) (n := tailSz) (by omega)
  rw [hsum] at m2
  have hu := u64_to_uninit (sp + BitVec.ofNat 64 (0xf0 + sz)) w
  rw [← sepConj_assoc, m0]
  exact Entails.trans (bupd_frame_left _ (bupd_frame_right _ hu))
    (bupd_mono (by rw [← sepConj_assoc, m1, m2]; exact Entails.rfl))

theorem cap_lt_pow63_add2_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 2#64 ≠ 0#64 := by
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem cap_lt_pow63_add2_not_ult2 {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 2#64).ult 2#64 = false := by
  rw [BitVec.ult_eq_decide]
  apply decide_eq_false
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem split_pts_8 (p : BitVec 64) (xs : List (BitVec 8))
    (h8 : 8 ≤ xs.length) (hlt : p.toNat + xs.length ≤ 2 ^ 64) :
    ptsTo p .full xs =
      (ptsToU64 p .full (word64OfBytesLE xs 0) ∗ ptsTo (p + 8#64) .full (xs.drop 8)) := by
  unfold ptsToU64
  have htake : leBytes64 (word64OfBytesLE xs 0) = xs.take 8 := by
    simpa using Carbon.Pure.leBytes64_word64OfBytesLE (xs := xs) (off := 0) h8
  conv_lhs => rw [← List.take_append_drop 8 xs, ← htake]
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 (word64OfBytesLE xs 0)) (bs2 := xs.drop 8)
    (by rw [length_leBytes64, List.length_drop]; omega)
  rw [length_leBytes64] at h; exact h

theorem vec_drop_to_uninit24 (p : BitVec 64) (cap : Nat) (bufPtr : BitVec 64)
    (elem : List (BitVec 8)) (hle : elem.length ≤ cap) (hb : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hc0 : cap ≠ 0) :
    (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
     ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 elem.length) ∗
     ptsTo bufPtr .full elem ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 elem.length) (cap - elem.length)) ⊢
      |==> (ptsToUninit p 24 ∗ ptsToUninit bufPtr cap) :=
  ProtoMergeV1DropVec.drop_one_vec_bupd p cap bufPtr elem hle hb hc0

/-! ## 2. `drop_glue<Chunked.*>` Error Blocks (`0x364`, `0x468`, `0x668`, `0x6ac`, `0x6fc`, `0x7ec`) -/

section DropLeaf

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx .linear heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

theorem v1_drop_escr_364 (mErr : V1State) (escrErr : V1State.Chunked.EkSentCt1Received)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x364#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        ChunkedEkSentCt1ReceivedPBOwn block (sp + 0xf0#64) .full escrErr ∗
        ptsToU64 (sp + 0x180#64) .full msgPtr ∗
        ptsToUninit (sp + 0x188#64) 0x148 ∗
        SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1; have hv368 := veneerAt_of_all deps.h_ven_v1 (off := 0x368)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, hb330, _, _, hb_f0, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed : deps.dropChunkedStack ≤ deps.calleeStackU := (hstk.2.2.2.2.2 rfl)
  have hb90 : (sp + 0xf0#64).toNat + 0x90 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  have hrb_eq : rb = { rb with sp := sp } := by cases rb; dsimp only [sp] at hrb_sp ⊢; rw [hrb_sp]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x368
  sym_call (drop_no_refund_u_ok deps.codec (deps.drop_chunked_escr_ok rfl (sp + 0xf0#64) escrErr pa sa))
  sym_steps to 0xa8c; sym_bind_regs rba8c
  apply Reaches.bupd_left
  · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x90 ∗
       ptsToU64 (sp + BitVec.ofNat 64 (0xf0 + 0x90)) .full msgPtr ∗
       ptsToUninit (sp + BitVec.ofNat 64 (0xf0 + 0x90 + 8)) 0x148) ∗ _)
    exact bupd_frame_right _ (merge_slot_2d0 sp 0x90 0x148 msgPtr (by dsimp only [sp]; omega) rfl)
  · exact Reaches.mono_pre (by dsimp only [rba8c, sp]; sep_perm)
      (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        mErr pa sa e rb0 rba8c hmm hsp0 hsp_b rfl (hsimd.of_sym_call rba8c hcs)
        hp_step hs_step hpa' hsa')

theorem v1_drop_hs_468 (mErr : V1State) (hsErr : V1State.Chunked.HeaderSent)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x468#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        ChunkedHeaderSentPBOwn block (sp + 0xf0#64) .full hsErr ∗
        ptsToU64 (sp + 0x1a0#64) .full msgPtr ∗
        ptsToUninit (sp + 0x1a8#64) 0x128 ∗
        SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1; have hv46c := veneerAt_of_all deps.h_ven_v1 (off := 0x46c)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, hb330, _, _, hb_f0, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed : deps.dropChunkedStack ≤ deps.calleeStackU := (hstk.2.2.2.2.2 rfl)
  have hbb0 : (sp + 0xf0#64).toNat + 0xb0 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  have hrb_eq : rb = { rb with sp := sp } := by cases rb; dsimp only [sp] at hrb_sp ⊢; rw [hrb_sp]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x46c
  sym_call (drop_no_refund_u_ok deps.codec (deps.drop_chunked_hs_ok rfl (sp + 0xf0#64) hsErr pa sa))
  sym_steps to 0xa8c; sym_bind_regs rba8c
  apply Reaches.bupd_left
  · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0xb0 ∗
       ptsToU64 (sp + BitVec.ofNat 64 (0xf0 + 0xb0)) .full msgPtr ∗
       ptsToUninit (sp + BitVec.ofNat 64 (0xf0 + 0xb0 + 8)) 0x128) ∗ _)
    exact bupd_frame_right _ (merge_slot_2d0 sp 0xb0 0x128 msgPtr (by dsimp only [sp]; omega) rfl)
  · exact Reaches.mono_pre (by dsimp only [rba8c, sp]; sep_perm)
      (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        mErr pa sa e rb0 rba8c hmm hsp0 hsp_b rfl (hsimd.of_sym_call rba8c hcs)
        hp_step hs_step hpa' hsa')

theorem v1_drop_cr_668 (mErr : V1State) (crErr : V1State.Chunked.Ct1Received)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x668#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        ChunkedCt1ReceivedPBOwn block (sp + 0xf0#64) .full crErr ∗
        ptsToU64 (sp + 0x190#64) .full msgPtr ∗
        ptsToUninit (sp + 0x198#64) 0x138 ∗
        SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1; have hv66c := veneerAt_of_all deps.h_ven_v1 (off := 0x66c)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, hb330, _, _, hb_f0, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed : deps.dropChunkedStack ≤ deps.calleeStackU := (hstk.2.2.2.2.2 rfl)
  have hba0 : (sp + 0xf0#64).toNat + 0xa0 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  have hrb_eq : rb = { rb with sp := sp } := by cases rb; dsimp only [sp] at hrb_sp ⊢; rw [hrb_sp]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x66c
  sym_call (drop_no_refund_u_ok deps.codec (deps.drop_chunked_cr_ok rfl (sp + 0xf0#64) crErr pa sa))
  sym_steps to 0xa8c; sym_bind_regs rba8c
  apply Reaches.bupd_left
  · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0xa0 ∗
       ptsToU64 (sp + BitVec.ofNat 64 (0xf0 + 0xa0)) .full msgPtr ∗
       ptsToUninit (sp + BitVec.ofNat 64 (0xf0 + 0xa0 + 8)) 0x138) ∗ _)
    exact bupd_frame_right _ (merge_slot_2d0 sp 0xa0 0x138 msgPtr (by dsimp only [sp]; omega) rfl)
  · exact Reaches.mono_pre (by dsimp only [rba8c, sp]; sep_perm)
      (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        mErr pa sa e rb0 rba8c hmm hsp0 hsp_b rfl (hsimd.of_sym_call rba8c hcs)
        hp_step hs_step hpa' hsa')

theorem v1_drop_ks_668 (mErr : V1State) (ksErr : V1State.Chunked.KeysSampled)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x668#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        ChunkedKeysSampledPBOwn block (sp + 0xf0#64) .full ksErr ∗
        ptsToU64 (sp + 0x190#64) .full msgPtr ∗
        ptsToUninit (sp + 0x198#64) 0x138 ∗
        SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  rw [chunkedKeysSampled_eq_ct1Received]
  exact v1_drop_cr_668 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
    mErr _ pa sa e rb0 rb hmm hsp0 hsp_b hrb_sp hsimd hp_step hs_step hpa' hsa'

theorem v1_drop_nhr_6ac (mErr : V1State) (nhrErr : V1State.Chunked.NoHeaderReceived)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x6ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        ChunkedNoHeaderReceivedPBOwn block (sp + 0xf0#64) .full nhrErr ∗
        ptsToU64 (sp + 0x150#64) .full msgPtr ∗
        ptsToUninit (sp + 0x158#64) 0x178 ∗
        SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1; have hv6b0 := veneerAt_of_all deps.h_ven_v1 (off := 0x6b0)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, hb330, _, _, hb_f0, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed : deps.dropChunkedStack ≤ deps.calleeStackU := (hstk.2.2.2.2.2 rfl)
  have hb60 : (sp + 0xf0#64).toNat + 0x60 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  have hrb_eq : rb = { rb with sp := sp } := by cases rb; dsimp only [sp] at hrb_sp ⊢; rw [hrb_sp]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x6b0
  sym_call (drop_no_refund_u_ok deps.codec (deps.drop_chunked_nhr_ok rfl (sp + 0xf0#64) nhrErr pa sa))
  sym_steps to 0xa8c; sym_bind_regs rba8c
  apply Reaches.bupd_left
  · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x60 ∗
       ptsToU64 (sp + BitVec.ofNat 64 (0xf0 + 0x60)) .full msgPtr ∗
       ptsToUninit (sp + BitVec.ofNat 64 (0xf0 + 0x60 + 8)) 0x178) ∗ _)
    exact bupd_frame_right _ (merge_slot_2d0 sp 0x60 0x178 msgPtr (by dsimp only [sp]; omega) rfl)
  · exact Reaches.mono_pre (by dsimp only [rba8c, sp]; sep_perm)
      (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        mErr pa sa e rb0 rba8c hmm hsp0 hsp_b rfl (hsimd.of_sym_call rba8c hcs)
        hp_step hs_step hpa' hsa')

theorem v1_drop_hr_6fc (mErr : V1State) (hrErr : V1State.Chunked.HeaderReceived)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x6fc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        ChunkedHeaderReceivedPBOwn block (sp + 0xf0#64) .full hrErr ∗
        ptsToU64 (sp + 0x168#64) .full msgPtr ∗
        ptsToUninit (sp + 0x170#64) 0x160 ∗
        SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1; have hv700 := veneerAt_of_all deps.h_ven_v1 (off := 0x700)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, hb330, _, _, hb_f0, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed : deps.dropChunkedStack ≤ deps.calleeStackU := (hstk.2.2.2.2.2 rfl)
  have hb78 : (sp + 0xf0#64).toNat + 0x78 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  have hrb_eq : rb = { rb with sp := sp } := by cases rb; dsimp only [sp] at hrb_sp ⊢; rw [hrb_sp]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x700
  sym_call (drop_no_refund_u_ok deps.codec (deps.drop_chunked_hr_ok rfl (sp + 0xf0#64) hrErr pa sa))
  sym_steps to 0xa8c; sym_bind_regs rba8c
  apply Reaches.bupd_left
  · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x78 ∗
       ptsToU64 (sp + BitVec.ofNat 64 (0xf0 + 0x78)) .full msgPtr ∗
       ptsToUninit (sp + BitVec.ofNat 64 (0xf0 + 0x78 + 8)) 0x160) ∗ _)
    exact bupd_frame_right _ (merge_slot_2d0 sp 0x78 0x160 msgPtr (by dsimp only [sp]; omega) rfl)
  · exact Reaches.mono_pre (by dsimp only [rba8c, sp]; sep_perm)
      (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        mErr pa sa e rb0 rba8c hmm hsp0 hsp_b rfl (hsimd.of_sym_call rba8c hcs)
        hp_step hs_step hpa' hsa')

theorem v1_drop_ercs_7ec (mErr : V1State) (ercsErr : V1State.Chunked.EkReceivedCt1Sampled)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64)
    (hx25 : rb.x25 = (rb0.sp - 0x330#64) + 0xf0#64)
    (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x7ec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        ChunkedEkReceivedCt1SampledPBOwn block (sp + 0xf0#64) .full ercsErr ∗
        ptsToU64 (sp + 0x1a8#64) .full msgPtr ∗
        ptsToUninit (sp + 0x1b0#64) 0x120 ∗
        SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1
  have hv7fc := veneerAt_of_all deps.h_ven_v1 (off := 0x7fc)
  have hv810 := veneerAt_of_all deps.h_ven_v1 (off := 0x810)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, hb330, _, _, hb_f0, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed_uc : deps.dropChunkedStack ≤ deps.calleeStackU := (hstk.2.2.2.2.2 rfl)
  have hneed_pe : deps.dropPolyEncStack ≤ deps.calleeStackU := (hstk.2.2.2.2.1 rfl)
  dsimp only [ChunkedEkReceivedCt1SampledPBOwn]
  sym_open_inv
  have h170_eq : (sp + 0xf0#64) + 0x80#64 = sp + 0x170#64 := by bv_omega
  rw [h170_eq]
  have h_at800 : ∀ (rb800 : MachineRegs),
      rb800.sp = sp → rb800.x21 = rb.x21 → rb800.x25 = sp + 0xf0#64 → SimdPreserved rb0 rb800 →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x800#64)
        (ctx ∗ regsOwn rb800 ∗ StackBelow sp deps.calleeStackU ∗
          ptsToUninit sp 0x170 ∗
          OptPolyEncoderPBOwn block (sp + 0x170#64) .full ercsErr.sendingCt1 ∗
          ptsToU64 (sp + 0x1a8#64) .full msgPtr ∗
          ptsToUninit (sp + 0x1b0#64) 0x120 ∗
          SavedFrameV1 sp rb0 ∗ V1StatePBOwn block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
    intro rb800 hs2 hx21_2 hx25_2 hsimd2
    have hrb2 : rb800 = { rb800 with sp := sp, x21 := rb.x21, x25 := sp + 0xf0#64 } := by
      cases rb800; dsimp only at *; rw [hs2, hx21_2, hx25_2]
    conv in regsOwn _ => rw [hrb2]
    have hm_2d0 :
        (ptsToUninit sp 0x170 ∗ ptsToUninit (sp + 0x170#64) 0x38 ∗
         ptsToU64 (sp + 0x1a8#64) .full msgPtr ∗ ptsToUninit (sp + 0x1b0#64) 0x120) ⊢
          |==> ptsToUninit sp 0x2d0 := by
      have m0 := ptsToUninit_merge_step (base := sp) (m := 0x170) (n := 0x38) (by omega)
      have m1 := ptsToUninit_merge_step (base := sp) (m := 0x1a8) (n := 8) (by omega)
      have m2 := ptsToUninit_merge_step (base := sp) (m := 0x1b0) (n := 0x120) (by omega)
      rw [show (0x170 + 0x38 : Nat) = 0x1a8 from rfl] at m0
      rw [show (0x1a8 + 8 : Nat) = 0x1b0 from rfl] at m1
      rw [show (0x1b0 + 0x120 : Nat) = 0x2d0 from rfl] at m2
      rw [← sepConj_assoc, m0]
      exact Entails.trans (bupd_frame_left _ (bupd_frame_right _ (u64_to_uninit (sp + 0x1a8#64) msgPtr)))
        (bupd_mono (by rw [← sepConj_assoc, m1, m2]; exact Entails.rfl))
    rcases henc : ercsErr.sendingCt1 with _ | enc
    · dsimp only [OptPolyEncoderPBOwn]; sym_open_inv as ⟨tail⟩
      have hb_38 : (sp + 0x170#64).toNat + 0x38 ≤ 2 ^ 64 := ‹_›
      have htail48 : tail.length = 48 := ‹_›
      sym_steps to 0xa8c; sym_bind_regs rba8c
      apply Reaches.bupd_left
      · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit sp 0x170 ∗
           (ptsToU64 (sp + 0x170#64) .full vecNoneNicheWord ∗ ptsTo ((sp + 0x170#64) + 8#64) .full tail) ∗
           ptsToU64 (sp + 0x1a8#64) .full msgPtr ∗ ptsToUninit (sp + 0x1b0#64) 0x120) ∗ _)
        apply bupd_frame_right
        exact Entails.trans (bupd_frame_left _ (bupd_frame_right _
          (niche_none_to_uninit (sp + 0x170#64) vecNoneNicheWord tail 0x38 (by omega) hb_38)))
          (Entails.trans (bupd_mono hm_2d0) (Entails.of_eq (bupd_trans _)))
      · exact Reaches.mono_pre (by dsimp only [rba8c, sp]; sep_perm)
          (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            mErr pa sa e rb0 rba8c hmm hsp0 hsp_b rfl (hsimd2.of_step rba8c) hp_step hs_step hpa' hsa')
    · dsimp only [OptPolyEncoderPBOwn]
      sep_rw [polyEncoderPBOwn_peek_word0 block (sp + 0x170#64) enc]
      sym_open_inv as ⟨w_pe, Rest_pe⟩
      have hb_38 : (sp + 0x170#64).toNat + 0x38 ≤ 2 ^ 64 := ‹_›
      have hne_m1 : w_pe + 1#64 ≠ 0#64 := ‹_›
      have hre_pe : (ptsToU64 (sp + 0x170#64) .full w_pe ∗ Rest_pe) ⊢
          PolynomialEncoderPBOwn block (sp + 0x170#64) .full enc := ‹_›
      sym_steps to 0x808; sym_branch hcmn
      · exfalso; exact hne_m1 (eq_of_beq hcmn)
      · sym_steps to 0x810
        sep_rw [hre_pe]
        sym_call (drop_no_refund_u_ok deps.codec (deps.drop_poly_enc_ok rfl (sp + 0x170#64) enc pa sa))
        sym_steps to 0xa8c; sym_bind_regs rba8c
        apply Reaches.bupd_left
        · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
            (ptsToUninit sp 0x170 ∗ ptsToUninit (sp + 0x170#64) 0x38 ∗
             ptsToU64 (sp + 0x1a8#64) .full msgPtr ∗ ptsToUninit (sp + 0x1b0#64) 0x120) ∗ _)
          exact bupd_frame_right _ hm_2d0
        · exact Reaches.mono_pre (by dsimp only [rba8c, sp]; sep_perm)
            (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
              mErr pa sa e rb0 rba8c hmm hsp0 hsp_b rfl (hsimd2.of_sym_call rba8c hcs)
              hp_step hs_step hpa' hsa')
  have hrb_eq : rb = { rb with sp := sp, x25 := sp + 0xf0#64 } := by
    cases rb; dsimp only [sp] at hrb_sp hx25 ⊢; rw [hrb_sp, hx25]
  conv in regsOwn _ => rw [hrb_eq]
  have hm170 : (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x80) = ptsToUninit sp 0x170 :=
    ptsToUninit_merge_step (base := sp) (m := 0xf0) (n := 0x80) (by omega)
  rcases huc : ercsErr.uc with _ | u
  · dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]; sym_open_inv as ⟨tail⟩
    have hb_80 : (sp + 0xf0#64).toNat + 0x80 ≤ 2 ^ 64 := ‹_›
    have htail120 : tail.length = 120 := ‹_›
    sym_steps to 0x800; sym_bind_regs rb800
    apply Reaches.bupd_left
    · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToUninit sp 0xf0 ∗
         (ptsToU64 (sp + 0xf0#64) .full vecNoneNicheWord ∗ ptsTo ((sp + 0xf0#64) + 8#64) .full tail)) ∗ _)
      exact bupd_frame_right _ (Entails.trans (bupd_frame_left _
        (niche_none_to_uninit (sp + 0xf0#64) vecNoneNicheWord tail 0x80 (by omega) hb_80))
        (bupd_mono (Entails.of_eq hm170)))
    · exact Reaches.mono_pre (by sep_perm) (h_at800 rb800 rfl rfl rfl (hsimd.of_step rb800))
  · dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
    sep_rw [unchunkedCSER_peek_word0 block (sp + 0xf0#64) u]
    sym_open_inv as ⟨w_uc, Rest_uc⟩
    have hb_80 : (sp + 0xf0#64).toNat + 0x80 ≤ 2 ^ 64 := ‹_›
    have hne_m1 : w_uc + 1#64 ≠ 0#64 := ‹_›
    have hreclose_uc : (ptsToU64 (sp + 0xf0#64) .full w_uc ∗ Rest_uc) ⊢
        UnchunkedCt1SentEkReceivedPBOwn block (sp + 0xf0#64) .full u := ‹_›
    sym_steps to 0x7f4; sym_branch hcmn
    · exfalso; exact hne_m1 (eq_of_beq hcmn)
    · sym_steps to 0x7fc
      sep_rw [hreclose_uc]
      sym_call (drop_no_refund_u_ok deps.codec (deps.drop_unchunked_cser_ok rfl (sp + 0xf0#64) u pa sa))
      sym_bind_regs rb800
      refine Reaches.mono_pre ?_ (h_at800 rb800 rfl rfl rfl (hsimd.of_sym_call rb800 hcs))
      apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x80) ∗ _)
      rw [hm170]; sep_perm

end DropLeaf

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropLeaf
