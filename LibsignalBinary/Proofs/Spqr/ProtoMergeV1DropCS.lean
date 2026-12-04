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
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec

/-!
# SPQR v1.6.0 `V1State::merge` `Chunked::Ct1Sampled` Error-Drop Helper (`ProtoMergeV1DropCS`)

Proves `0-sorry` symbolic execution lemmas for the `0x59c..0x5bc` slice deallocation loop and
`v1_drop_cs_554` (`0x554..0x5bc`) inside `mergeV1StateAtom`, for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropCS

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn
  ptsToUninit_merge_step emp_sepConj sepConj_assoc bupd_mono)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (V1State pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (DecodeErr mergeMessage)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn OptUnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn
  ChunkedCt1SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeV1StateAtom
  prostErrStepPhys prostErrStepSlots mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (unchunkedCt1Sent_eq_ct1SentEkReceived)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (V1MergeDepsU drop_no_refund_u_ok
  SimdPreserved SavedFrameV1 v1_sp_bounds v1Post)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec (ofNat_eq_zero_of_lt bv_sub_one_eq
  bupd_frame_right bupd_frame_left bupd_sep
  u64_to_uninit hdr24_to_uninit niche_none_to_uninit polyDec_tail16_to_uninit
  polyEncoderPBOwn_peek_word0 unchunkedCSER_peek_word0
  drop_one_vec_bupd v1_drop_a84_err v1_drop_outer_818)

section DropCS

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx .linear heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

private theorem v1_drop_slice_loop_5a8 (mErr : V1State) (bufPtr : BitVec 64) (cap endLen pa sa : Nat)
    (e : DecodeErr) (rb0 : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hcap_ne : cap ≠ 0) (hcap_lt : cap * 24 < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_b : bufPtr.toNat + cap * 24 ≤ 2 ^ 64)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots)
    (elems : List (List (BitVec 8))) (done : Nat) (rb : MachineRegs)
    (hne : elems ≠ []) (hle_cap : done + elems.length ≤ cap)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hx22 : rb.x22 = bufPtr)
    (hx23 : rb.x23 = BitVec.ofNat 64 cap) (hx24 : rb.x24 = BitVec.ofNat 64 elems.length)
    (hx25 : rb.x25 = bufPtr + BitVec.ofNat 64 (done * 24) + 8#64)
    (hsimd : SimdPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x5a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗
        ptsToUninit bufPtr (done * 24) ∗
        SpqrByteVecSliceOwn block (bufPtr + BitVec.ofNat 64 (done * 24)) .full elems ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 ((done + elems.length) * 24)) ((cap - (done + elems.length)) * 24) ∗
        block bufPtr (cap * 24) ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  induction elems generalizing done rb with
  | nil => exact absurd rfl hne
  | cons elem rest ih =>
    have _hcode := deps.h_code_v1; have hv5b8 := veneerAt_of_all deps.h_ven_v1 (off := 0x5b8)
    have hstk := deps.calleeStackU_bounds; have hbstk := deps.codec.baseCalleeStack_bounds
    have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
    have hneed_free : deps.codec.freeStack ≤ deps.calleeStackU := Nat.le_trans hbstk.2.2.2.1 (hstk.2.2.2.1 rfl)
    let elemPtr := bufPtr + BitVec.ofNat 64 (done * 24)
    have hnext_ptr : elemPtr + 24#64 = bufPtr + BitVec.ofNat 64 ((done + 1) * 24) := by
      dsimp only [elemPtr]
      rw [show (done + 1) * 24 = done * 24 + 24 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    have hnext_x25 : elemPtr + 32#64 = bufPtr + BitVec.ofNat 64 ((done + 1) * 24) + 8#64 := by
      rw [show (32#64 : BitVec 64) = 24#64 + 8#64 from rfl, ← BitVec.add_assoc, hnext_ptr]
    have htot_eq : done + (elem :: rest).length = (done + 1) + rest.length := by simp [List.length_cons]; omega
    dsimp only [SpqrByteVecSliceOwn]
    conv in SpqrByteVecOwn _ _ _ _ => unfold SpqrByteVecOwn
    sym_open_inv as ⟨cap_e, ptr_e⟩
    have hle_e : elem.length ≤ cap_e := ‹_›
    have hcap_e63 : cap_e < 2 ^ 63 := ‹_›
    have hptr_ne : ptr_e ≠ 0#64 := ‹_›
    have hb_ptre : ptr_e.toNat + cap_e ≤ 2 ^ 64 := ‹_›
    have hrb_eq : rb =
        { rb with
          sp := rb0.sp - 0x330#64, x22 := bufPtr, x23 := BitVec.ofNat 64 cap,
          x24 := BitVec.ofNat 64 (elem :: rest).length, x25 := elemPtr + 8#64 } := by
      cases rb; dsimp only [elemPtr] at *; rw [hrb_sp, hx22, hx23, hx24, hx25]
    conv in regsOwn _ => rw [hrb_eq]
    have h_step59c : ∀ (rb59c : MachineRegs),
        rb59c.sp = rb0.sp - 0x330#64 → rb59c.x21 = rb.x21 → rb59c.x22 = bufPtr →
        rb59c.x23 = BitVec.ofNat 64 cap → rb59c.x24 = BitVec.ofNat 64 (elem :: rest).length →
        rb59c.x25 = elemPtr + 8#64 → SimdPreserved rb0 rb59c →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x59c#64)
          (ctx ∗ regsOwn rb59c ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
            ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
            V1StatePBOwn block msgPtr .full mErr ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
            ProstDecodeErrOwn block rb.x21 3 ∗
            ptsToUninit bufPtr ((done + 1) * 24) ∗
            SpqrByteVecSliceOwn block (elemPtr + 24#64) .full rest ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 ((done + (elem :: rest).length) * 24))
              ((cap - (done + (elem :: rest).length)) * 24) ∗
            block bufPtr (cap * 24) ∗ heap pa sa)
          (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
      intro rb59c hs3 hx21_3 hx22_3 hx23_3 hx24_3 hx25_3 hsimd3
      have hrb3 : rb59c =
          { rb59c with
            sp := rb0.sp - 0x330#64, x21 := rb.x21, x22 := bufPtr, x23 := BitVec.ofNat 64 cap,
            x24 := BitVec.ofNat 64 (elem :: rest).length, x25 := elemPtr + 8#64 } := by
        cases rb59c; dsimp only at *; rw [hs3, hx21_3, hx22_3, hx23_3, hx24_3, hx25_3]
      conv in regsOwn _ => rw [hrb3]
      rcases rest with _ | ⟨e2, es⟩
      · simp only [List.length_singleton, SpqrByteVecSliceOwn, emp_sepConj] at *
        sym_steps to 0x818; sym_bind_regs rb818
        have hmerge_end :
            (ptsToUninit bufPtr ((done + 1) * 24) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 ((done + 1) * 24)) ((cap - (done + 1)) * 24)) =
            ptsToUninit bufPtr (cap * 24) := by
          have hm := ptsToUninit_merge_step (base := bufPtr) (m := (done + 1) * 24)
            (n := (cap - (done + 1)) * 24) (by omega)
          rwa [show (done + 1) * 24 + (cap - (done + 1)) * 24 = cap * 24 by omega] at hm
        refine Reaches.mono_pre ?_
          (v1_drop_outer_818 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            mErr bufPtr cap endLen pa sa e rb0 rb818 hmm hsp0 hsp_b hcap_lt hbuf_ne
            rfl rfl rfl (hsimd3.of_step rb818) hp_step hs_step hpa' hsa')
        simp only [hcap_ne, ↓reduceIte]
        refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit bufPtr ((done + 1) * 24) ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 ((done + 1) * 24)) ((cap - (done + 1)) * 24)) ∗ _) ?_
        rw [hmerge_end]; dsimp only [rb818]; sep_perm
      · have hlen_lt63 : (elem :: e2 :: es).length < 2 ^ 63 := by simp at hle_cap ⊢; omega
        sym_steps to 0x5a4; sym_branch hbeq
        · exfalso
          have hz := eq_of_beq hbeq
          have h := congrArg BitVec.toNat hz
          rw [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by simp at hlen_lt63 ⊢; omega)] at h
          simp at h
        · sym_bind_regs rbNext
          rw [hnext_ptr, htot_eq]
          refine Reaches.mono_pre (by dsimp only [rbNext]; sep_perm)
            (ih (done + 1) rbNext (by simp) (by simp at hle_cap ⊢; omega) rfl rfl rfl ?_ ?_ (hsimd3.of_step rbNext))
          · dsimp only [rbNext]
            have hnorm : ∀ a : BitVec 64, a + 0xfffffffffffffffe#64 + 1#64 = a - 1#64 := fun a => by bv_omega
            try rw [hnorm]
            rw [show es.length + 1 + 1 = (elem :: e2 :: es).length from rfl,
                bv_sub_one_eq (by simp) (by omega)]
            rfl
          · dsimp only [rbNext]; exact hnext_x25
    sym_step; sym_branch hcbz_e
    · have hc0 : cap_e = 0 := ofNat_eq_zero_of_lt (by omega) (beq_iff_eq.mp hcbz_e)
      subst hc0; simp only [↓reduceIte, emp_sepConj]
      sym_bind_regs rb59c
      have hm_pre := ptsToUninit_merge_step (base := bufPtr) (m := done * 24) (n := 24)
        (by simp at hle_cap; omega)
      rw [show done * 24 + 24 = (done + 1) * 24 by omega] at hm_pre
      apply Reaches.bupd_left
      · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit bufPtr (done * 24) ∗
           (ptsToU64 elemPtr .full 0#64 ∗ ptsToU64 (elemPtr + 8#64) .full ptr_e ∗
            ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 elem.length))) ∗ _)
        exact bupd_frame_right _ (Entails.trans (bupd_frame_left _ (hdr24_to_uninit _ _ _ _))
          (bupd_mono (Entails.of_eq hm_pre)))
      · exact Reaches.mono_pre (by sep_perm)
          (h_step59c rb59c rfl rfl rfl rfl rfl rfl (hsimd.of_step rb59c))
    · have hc_ne : cap_e ≠ 0 := fun h0 => by subst h0; simp at hcbz_e
      simp only [hc_ne, ↓reduceIte]
      sym_steps to 0x5b8
      have hm_pre := ptsToUninit_merge_step (base := bufPtr) (m := done * 24) (n := 24)
        (by simp at hle_cap; omega)
      rw [show done * 24 + 24 = (done + 1) * 24 by omega] at hm_pre
      have hm_vec : (ptsToUninit bufPtr (done * 24) ∗
          (ptsToUninit elemPtr 24 ∗ ptsToUninit ptr_e cap_e)) =
          ptsToUninit bufPtr ((done + 1) * 24) ∗ ptsToUninit ptr_e cap_e := by
        rw [← sepConj_assoc, hm_pre]
      sym_bind_regs rbCall
      apply Reaches.bupd_left
      · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit bufPtr (done * 24) ∗
           (ptsToU64 elemPtr .full (BitVec.ofNat 64 cap_e) ∗
            ptsToU64 (elemPtr + 8#64) .full ptr_e ∗
            ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 elem.length) ∗
            ptsTo ptr_e .full elem ∗
            ptsToUninit (ptr_e + BitVec.ofNat 64 elem.length) (cap_e - elem.length))) ∗ _)
        apply bupd_frame_right
        exact Entails.trans (bupd_frame_left _ (drop_one_vec_bupd elemPtr cap_e ptr_e elem hle_e hb_ptre hc_ne))
          (bupd_mono (Entails.of_eq hm_vec))
      · sym_call (deps.codec.dealloc_ok rfl ptr_e cap_e pa sa)
        sym_steps to 0x59c; sym_bind_regs rb59c
        exact Reaches.mono_pre (by sep_perm)
          (h_step59c rb59c rfl rfl rfl rfl rfl rfl (hsimd.of_sym_call rb59c hcs))

theorem v1_drop_cs_554 (mErr : V1State) (csErr : V1State.Chunked.Ct1Sampled)
    (endLen pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64)
    (hx25 : rb.x25 = (rb0.sp - 0x330#64) + 0xf0#64)
    (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x554#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        ChunkedCt1SampledPBOwn block (sp + 0xf0#64) .full csErr ∗
        ptsToU64 (sp + 0x1d0#64) .full msgPtr ∗
        ptsToUninit (sp + 0x1d8#64) 0xf8 ∗
        SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1
  have hv564 := veneerAt_of_all deps.h_ven_v1 (off := 0x564)
  have hv578 := veneerAt_of_all deps.h_ven_v1 (off := 0x578)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, _, _, hb_f0, hal_f0, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed_uc : deps.dropChunkedStack ≤ deps.calleeStackU := (hstk.2.2.2.2.2 rfl)
  have hneed_pe : deps.dropPolyEncStack ≤ deps.calleeStackU := (hstk.2.2.2.2.1 rfl)
  dsimp only [ChunkedCt1SampledPBOwn]
  sym_open_inv
  have h170_eq : (sp + 0xf0#64) + 0x80#64 = sp + 0x170#64 := by bv_omega
  have h1a8_eq : (sp + 0xf0#64) + 0xb8#64 = sp + 0x1a8#64 := by bv_omega
  rw [h170_eq, h1a8_eq]
  have h_at57c : ∀ (rb57c : MachineRegs),
      rb57c.sp = sp → rb57c.x21 = rb.x21 → SimdPreserved rb0 rb57c →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x57c#64)
        (ctx ∗ regsOwn rb57c ∗ StackBelow sp deps.calleeStackU ∗
          ptsToUninit sp 0x1a8 ∗
          OptPolyDecoderPBOwn block (sp + 0x1a8#64) .full csErr.receivingEk ∗
          ptsToU64 (sp + 0x1d0#64) .full msgPtr ∗
          ptsToUninit (sp + 0x1d8#64) 0xf8 ∗
          SavedFrameV1 sp rb0 ∗
          V1StatePBOwn block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
    intro rb57c hs3 hx21_3 hsimd3
    have hrb3 : rb57c = { rb57c with sp := sp, x21 := rb.x21 } := by
      cases rb57c; dsimp only at *; rw [hs3, hx21_3]
    conv in regsOwn _ => rw [hrb3]
    have hmerge_2d0 :
        (ptsToUninit sp 0x1a8 ∗ ptsToUninit (sp + 0x1a8#64) 40 ∗
         ptsToUninit (sp + 0x1d0#64) 8 ∗ ptsToUninit (sp + 0x1d8#64) 0xf8) =
        ptsToUninit sp 0x2d0 := by
      have m0 := ptsToUninit_merge_step (base := sp) (m := 0x1a8) (n := 40) (by omega)
      have m1 := ptsToUninit_merge_step (base := sp) (m := 0x1d0) (n := 8) (by omega)
      have m2 := ptsToUninit_merge_step (base := sp) (m := 0x1d8) (n := 0xf8) (by omega)
      rw [show (0x1a8 + 40 : Nat) = 0x1d0 from rfl] at m0
      rw [show (0x1d0 + 8 : Nat) = 0x1d8 from rfl] at m1
      rw [show (0x1d8 + 0xf8 : Nat) = 0x2d0 from rfl] at m2
      simp only [← sepConj_assoc, m0, m1, m2]
    rcases hdec : csErr.receivingEk with _ | dec
    · dsimp only [OptPolyDecoderPBOwn]; sym_open_inv as ⟨tail⟩
      have hb_28 : (sp + 0x1a8#64).toNat + 40 ≤ 2 ^ 64 := ‹_›
      have htail32 : tail.length = 32 := ‹_›
      sym_steps to 0xa84; sym_bind_regs rba84
      apply Reaches.bupd_left
      · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit sp 0x1a8 ∗
           (ptsToU64 (sp + 0x1a8#64) .full vecNoneNicheWord ∗ ptsTo ((sp + 0x1a8#64) + 8#64) .full tail) ∗
           ptsToU64 (sp + 0x1d0#64) .full msgPtr ∗ ptsToUninit (sp + 0x1d8#64) 0xf8) ∗ _)
        have hu1 := niche_none_to_uninit (sp + 0x1a8#64) vecNoneNicheWord tail 40 (by omega) hb_28
        have hu2 := u64_to_uninit (sp + 0x1d0#64) msgPtr
        apply bupd_frame_right
        exact Entails.trans (bupd_frame_left _ (bupd_sep hu1 (bupd_frame_right _ hu2)))
          (bupd_mono (Entails.of_eq hmerge_2d0))
      · exact Reaches.mono_pre (by dsimp only [rba84, sp]; sep_perm)
          (v1_drop_a84_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            mErr endLen pa sa e rb0 rba84 hmm hsp0 hsp_b rfl (hsimd3.of_step rba84) hp_step hs_step hpa' hsa')
    · dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
      sym_open_inv as ⟨pad, cap_v, ptr_v⟩
      have hpad7 : pad.length = 7 := ‹_›
      have hle_v : (pbToProtoPolyDecoder dec).pts.length ≤ cap_v := ‹_›
      have hcap_v63 : cap_v * 24 < 2 ^ 63 := ‹_›
      have hptr_ne : ptr_v ≠ 0#64 := ‹_›
      have hb_ptrv : ptr_v.toNat + cap_v * 24 ≤ 2 ^ 64 := ‹_›
      have hne_m1 := cap_add_one_ne_zero (by omega : cap_v < 2 ^ 63)
      have h1b0_eq : (sp + 0x1a8#64) + 8#64 = sp + 0x1b0#64 := by bv_omega
      have h1b8_eq : (sp + 0x1a8#64) + 16#64 = sp + 0x1b8#64 := by bv_omega
      rw [h1b0_eq, h1b8_eq]
      sym_steps to 0x584; sym_branch hcmn
      · exfalso; exact hne_m1 (eq_of_beq hcmn)
      · sym_steps to 0x590
        have hm40 : (ptsToUninit (sp + 0x1a8#64) 24 ∗ ptsToUninit ((sp + 0x1a8#64) + 0x18#64) 16) =
            ptsToUninit (sp + 0x1a8#64) 40 :=
          ptsToUninit_merge_step (base := sp + 0x1a8#64) (m := 24) (n := 16) (by omega)
        have hu_hdr := hdr24_to_uninit (sp + 0x1a8#64) (BitVec.ofNat 64 cap_v) ptr_v
          (BitVec.ofNat 64 (pbToProtoPolyDecoder dec).pts.length)
        rw [h1b0_eq, h1b8_eq] at hu_hdr
        have hu_t16 := polyDec_tail16_to_uninit (sp + 0x1a8#64)
          (pbToProtoPolyDecoder dec).ptsNeeded (pbToProtoPolyDecoder dec).polys
          (if (pbToProtoPolyDecoder dec).isComplete then 1#8 else 0#8) pad hpad7
        have hu_40 :
            ((ptsToU64 (sp + 0x1a8#64) .full (BitVec.ofNat 64 cap_v) ∗
              ptsToU64 (sp + 0x1b0#64) .full ptr_v ∗
              ptsToU64 (sp + 0x1b8#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder dec).pts.length)) ∗
             (ptsToU32 ((sp + 0x1a8#64) + 0x18#64) .full (pbToProtoPolyDecoder dec).ptsNeeded ∗
              ptsToU32 ((sp + 0x1a8#64) + 0x1c#64) .full (pbToProtoPolyDecoder dec).polys ∗
              ptsToU8 ((sp + 0x1a8#64) + 0x20#64) .full (if (pbToProtoPolyDecoder dec).isComplete then 1#8 else 0#8) ∗
              ptsTo ((sp + 0x1a8#64) + 0x21#64) .full pad)) ⊢ |==> ptsToUninit (sp + 0x1a8#64) 40 :=
          Entails.trans (bupd_sep hu_hdr hu_t16) (bupd_mono (Entails.of_eq hm40))
        have hu_msg := u64_to_uninit (sp + 0x1d0#64) msgPtr
        sym_branch hcbz_len
        · have hlen0 : (pbToProtoPolyDecoder dec).pts.length = 0 :=
            ofNat_eq_zero_of_lt (by omega) (beq_iff_eq.mp hcbz_len)
          have hnil : (pbToProtoPolyDecoder dec).pts = [] := List.eq_nil_of_length_eq_zero hlen0
          sym_bind_regs rb818
          have hif_eq :
              (if cap_v = 0 then emp
               else SpqrByteVecSliceOwn block ptr_v .full (pbToProtoPolyDecoder dec).pts ∗
                 (if Dfrac.full = Dfrac.full then
                    ptsToUninit (ptr_v + BitVec.ofNat 64 ((pbToProtoPolyDecoder dec).pts.length * 24))
                      ((cap_v - (pbToProtoPolyDecoder dec).pts.length) * 24) ∗
                    block ptr_v (cap_v * 24)
                  else emp)) =
              (if cap_v = 0 then emp else ptsToUninit ptr_v (cap_v * 24) ∗ block ptr_v (cap_v * 24)) := by
            rw [hnil]; simp [SpqrByteVecSliceOwn, emp_sepConj]
          rw [hif_eq]
          apply Reaches.bupd_left
          · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
              (ptsToUninit sp 0x1a8 ∗
               ((ptsToU64 (sp + 0x1a8#64) .full (BitVec.ofNat 64 cap_v) ∗
                 ptsToU64 (sp + 0x1b0#64) .full ptr_v ∗
                 ptsToU64 (sp + 0x1b8#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder dec).pts.length)) ∗
                (ptsToU32 ((sp + 0x1a8#64) + 0x18#64) .full (pbToProtoPolyDecoder dec).ptsNeeded ∗
                 ptsToU32 ((sp + 0x1a8#64) + 0x1c#64) .full (pbToProtoPolyDecoder dec).polys ∗
                 ptsToU8 ((sp + 0x1a8#64) + 0x20#64) .full (if (pbToProtoPolyDecoder dec).isComplete then 1#8 else 0#8) ∗
                 ptsTo ((sp + 0x1a8#64) + 0x21#64) .full pad)) ∗
               ptsToU64 (sp + 0x1d0#64) .full msgPtr ∗ ptsToUninit (sp + 0x1d8#64) 0xf8) ∗ _)
            apply bupd_frame_right
            exact Entails.trans (bupd_frame_left _ (bupd_sep hu_40 (bupd_frame_right _ hu_msg)))
              (bupd_mono (Entails.of_eq hmerge_2d0))
          · exact Reaches.mono_pre (by dsimp only [rb818, sp]; sep_perm)
              (v1_drop_outer_818 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
                mErr ptr_v cap_v endLen pa sa e rb0 rb818 hmm hsp0 hsp_b hcap_v63 hptr_ne
                rfl rfl rfl (hsimd3.of_step rb818) hp_step hs_step hpa' hsa')
        · have hpts_ne : (pbToProtoPolyDecoder dec).pts ≠ [] := fun hnil => by simp [hnil] at hcbz_len
          have hcap_ne : cap_v ≠ 0 := by
            have := List.length_pos_iff.mpr hpts_ne; omega
          simp only [hcap_ne, ↓reduceIte]
          sym_steps to 0x5a8; sym_bind_regs rb5a8
          apply Reaches.bupd_left
          · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
              (ptsToUninit sp 0x1a8 ∗
               ((ptsToU64 (sp + 0x1a8#64) .full (BitVec.ofNat 64 cap_v) ∗
                 ptsToU64 (sp + 0x1b0#64) .full ptr_v ∗
                 ptsToU64 (sp + 0x1b8#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder dec).pts.length)) ∗
                (ptsToU32 ((sp + 0x1a8#64) + 0x18#64) .full (pbToProtoPolyDecoder dec).ptsNeeded ∗
                 ptsToU32 ((sp + 0x1a8#64) + 0x1c#64) .full (pbToProtoPolyDecoder dec).polys ∗
                 ptsToU8 ((sp + 0x1a8#64) + 0x20#64) .full (if (pbToProtoPolyDecoder dec).isComplete then 1#8 else 0#8) ∗
                 ptsTo ((sp + 0x1a8#64) + 0x21#64) .full pad)) ∗
               ptsToU64 (sp + 0x1d0#64) .full msgPtr ∗ ptsToUninit (sp + 0x1d8#64) 0xf8) ∗ _)
            apply bupd_frame_right
            exact Entails.trans (bupd_frame_left _ (bupd_sep hu_40 (bupd_frame_right _ hu_msg)))
              (bupd_mono (Entails.of_eq hmerge_2d0))
          · refine Reaches.mono_pre ?_
              (v1_drop_slice_loop_5a8 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
                mErr ptr_v cap_v endLen pa sa e rb0 hmm hsp0 hsp_b hcap_ne hcap_v63 hptr_ne hb_ptrv
                hp_step hs_step hpa' hsa' (pbToProtoPolyDecoder dec).pts 0 rb5a8 hpts_ne (by omega)
                rfl rfl rfl rfl (by simp [rb5a8]) (hsimd3.of_step rb5a8))
            have hz_pts : ptsToUninit ptr_v (0 * 24) = emp := Carbon.ptsToUninit_zero ptr_v
            rw [hz_pts, emp_sepConj, show ptr_v + BitVec.ofNat 64 (0 * 24) = ptr_v by simp, Nat.zero_add]
            dsimp only [rb5a8, sp]; sep_perm
  have h_at568 : ∀ (rb568 : MachineRegs),
      rb568.sp = sp → rb568.x21 = rb.x21 → rb568.x25 = sp + 0xf0#64 → SimdPreserved rb0 rb568 →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x568#64)
        (ctx ∗ regsOwn rb568 ∗ StackBelow sp deps.calleeStackU ∗
          ptsToUninit sp 0x170 ∗
          OptPolyEncoderPBOwn block (sp + 0x170#64) .full csErr.sendingCt1 ∗
          OptPolyDecoderPBOwn block (sp + 0x1a8#64) .full csErr.receivingEk ∗
          ptsToU64 (sp + 0x1d0#64) .full msgPtr ∗
          ptsToUninit (sp + 0x1d8#64) 0xf8 ∗
          SavedFrameV1 sp rb0 ∗
          V1StatePBOwn block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
    intro rb568 hs2 hx21_2 hx25_2 hsimd2
    have hrb2 : rb568 = { rb568 with sp := sp, x21 := rb.x21, x25 := sp + 0xf0#64 } := by
      cases rb568; dsimp only at *; rw [hs2, hx21_2, hx25_2]
    conv in regsOwn _ => rw [hrb2]
    have hm1a8 : (ptsToUninit sp 0x170 ∗ ptsToUninit (sp + 0x170#64) 0x38) = ptsToUninit sp 0x1a8 :=
      ptsToUninit_merge_step (base := sp) (m := 0x170) (n := 0x38) (by omega)
    rcases henc : csErr.sendingCt1 with _ | enc
    · dsimp only [OptPolyEncoderPBOwn]; sym_open_inv as ⟨tail⟩
      have hb_38 : (sp + 0x170#64).toNat + 0x38 ≤ 2 ^ 64 := ‹_›
      have htail48 : tail.length = 48 := ‹_›
      sym_steps to 0x57c; sym_bind_regs rb57c
      apply Reaches.bupd_left
      · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit sp 0x170 ∗
           (ptsToU64 (sp + 0x170#64) .full vecNoneNicheWord ∗ ptsTo ((sp + 0x170#64) + 8#64) .full tail)) ∗ _)
        exact bupd_frame_right _ (Entails.trans (bupd_frame_left _
          (niche_none_to_uninit (sp + 0x170#64) vecNoneNicheWord tail 0x38 (by omega) hb_38))
          (bupd_mono (Entails.of_eq hm1a8)))
      · exact Reaches.mono_pre (by sep_perm) (h_at57c rb57c rfl rfl (hsimd2.of_step rb57c))
    · dsimp only [OptPolyEncoderPBOwn]
      sep_rw [polyEncoderPBOwn_peek_word0 block (sp + 0x170#64) enc]
      sym_open_inv as ⟨w_pe, Rest_pe⟩
      have hb_38 : (sp + 0x170#64).toNat + 0x38 ≤ 2 ^ 64 := ‹_›
      have hne_m1 : w_pe + 1#64 ≠ 0#64 := ‹_›
      have hre_pe : (ptsToU64 (sp + 0x170#64) .full w_pe ∗ Rest_pe) ⊢
          PolynomialEncoderPBOwn block (sp + 0x170#64) .full enc := ‹_›
      sym_steps to 0x570; sym_branch hcmn
      · exfalso; exact hne_m1 (eq_of_beq hcmn)
      · sym_steps to 0x578
        sep_rw [hre_pe]
        sym_call (drop_no_refund_u_ok deps.codec (deps.drop_poly_enc_ok rfl (sp + 0x170#64) enc pa sa))
        sym_bind_regs rb57c
        refine Reaches.mono_pre ?_ (h_at57c rb57c rfl rfl (hsimd2.of_sym_call rb57c hcs))
        refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit sp 0x170 ∗ ptsToUninit (sp + 0x170#64) 0x38) ∗ _) ?_
        rw [hm1a8]; sep_perm
  have hrb_eq : rb = { rb with sp := sp, x25 := sp + 0xf0#64 } := by
    cases rb; dsimp only [sp] at hrb_sp hx25 ⊢; rw [hrb_sp, hx25]
  conv in regsOwn _ => rw [hrb_eq]
  have hm170 : (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x80) = ptsToUninit sp 0x170 :=
    ptsToUninit_merge_step (base := sp) (m := 0xf0) (n := 0x80) (by omega)
  rcases huc : csErr.uc with _ | u
  · dsimp only [OptUnchunkedCt1SentPBOwn]; sym_open_inv as ⟨tail⟩
    have hb_80 : (sp + 0xf0#64).toNat + 0x80 ≤ 2 ^ 64 := ‹_›
    have htail120 : tail.length = 120 := ‹_›
    sym_steps to 0x568; sym_bind_regs rb568
    apply Reaches.bupd_left
    · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToUninit sp 0xf0 ∗
         (ptsToU64 (sp + 0xf0#64) .full vecNoneNicheWord ∗ ptsTo ((sp + 0xf0#64) + 8#64) .full tail)) ∗ _)
      exact bupd_frame_right _ (Entails.trans (bupd_frame_left _
        (niche_none_to_uninit (sp + 0xf0#64) vecNoneNicheWord tail 0x80 (by omega) hb_80))
        (bupd_mono (Entails.of_eq hm170)))
    · exact Reaches.mono_pre (by sep_perm) (h_at568 rb568 rfl rfl rfl (hsimd.of_step rb568))
  · dsimp only [OptUnchunkedCt1SentPBOwn]
    rw [unchunkedCt1Sent_eq_ct1SentEkReceived]
    let u' : V1State.Unchunked.Ct1SentEkReceived :=
      { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 }
    sep_rw [unchunkedCSER_peek_word0 block (sp + 0xf0#64) u']
    sym_open_inv as ⟨w_uc, Rest_uc⟩
    have hb_80 : (sp + 0xf0#64).toNat + 0x80 ≤ 2 ^ 64 := ‹_›
    have hne_m1 : w_uc + 1#64 ≠ 0#64 := ‹_›
    have hreclose_uc : (ptsToU64 (sp + 0xf0#64) .full w_uc ∗ Rest_uc) ⊢
        UnchunkedCt1SentEkReceivedPBOwn block (sp + 0xf0#64) .full u' := ‹_›
    sym_steps to 0x55c; sym_branch hcmn
    · exfalso; exact hne_m1 (eq_of_beq hcmn)
    · sym_steps to 0x564
      sep_rw [hreclose_uc]
      sym_call (drop_no_refund_u_ok deps.codec (deps.drop_unchunked_cser_ok rfl (sp + 0xf0#64) u' pa sa))
      sym_bind_regs rb568
      refine Reaches.mono_pre ?_ (h_at568 rb568 rfl rfl rfl (hsimd.of_sym_call rb568 hcs))
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x80) ∗ _) ?_
      rw [hm170]; sep_perm

end DropCS

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropCS
