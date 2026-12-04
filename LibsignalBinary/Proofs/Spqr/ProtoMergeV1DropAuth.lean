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
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropLeaf

/-!
# SPQR v1.6.0 `V1State::merge` Inline Authenticator Error-Drop Helpers (`ProtoMergeV1DropAuth`)

Proves `0-sorry` symbolic execution lemmas for `v1_drop_c2s_748` (`0x748..0x794`, `Ct2Sampled`)
and `v1_drop_ku_5d8_err` (`0x5d8..0x61c`, `KeysUnsampled`) inside `mergeV1StateAtom`, for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropAuth

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches emp ptsTo ptsToU64 ptsToUninit regsOwn
  ptsToUninit_merge_step emp_sepConj sepConj_assoc bupd_mono bupd_trans)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (DecodeErr mergeMessage)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptProtoAuthenticatorOwn
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn OptUnchunkedKeysUnsampledPBOwn UnchunkedKeysUnsampledPBOwn
  OptUnchunkedCt2SentPBOwn UnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeV1StateAtom
  prostErrStepPhys prostErrStepSlots mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (err_ptr_ne_zero cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (V1MergeDepsU drop_no_refund_u_ok
  SimdPreserved SavedFrameV1 v1_sp_bounds v1Post v1_join_a8c_err)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec (ofNat_eq_zero_of_lt
  bupd_frame_right bupd_frame_left bupd_sep
  u64_to_uninit hdr24_to_uninit niche_none_to_uninit polyEncoderPBOwn_peek_word0)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropLeaf (cap_lt_pow63_add2_ne_zero
  cap_lt_pow63_add2_not_ult2 split_pts_8 vec_drop_to_uninit24)

private theorem split_ku_niche_tail (sp : BitVec 64) (tail : List (BitVec 8))
    (h32 : 32 ≤ tail.length) (hb : (sp + 0xf0#64).toNat + (8 + tail.length) ≤ 2 ^ 64) :
    ptsTo ((sp + 0xf0#64) + 8#64) .full tail =
      (ptsToU64 (sp + 0xf8#64) .full (word64OfBytesLE tail 0) ∗
       ptsToU64 (sp + 0x100#64) .full (word64OfBytesLE (tail.drop 8) 0) ∗
       ptsToU64 (sp + 0x108#64) .full (word64OfBytesLE (tail.drop 16) 0) ∗
       ptsToU64 (sp + 0x110#64) .full (word64OfBytesLE (tail.drop 24) 0) ∗
       ptsTo (sp + 0x118#64) .full (tail.drop 32)) := by
  have hf8 : (sp + 0xf0#64) + 8#64 = sp + 0xf8#64 := by rw [BitVec.add_assoc]; rfl
  have hb0 : (sp + 0xf8#64).toNat + tail.length ≤ 2 ^ 64 := by
    rw [← hf8, BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hb1 : (sp + 0x100#64).toNat + (tail.drop 8).length ≤ 2 ^ 64 := by
    rw [show sp + 0x100#64 = (sp + 0xf0#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
        BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega), List.length_drop]; omega
  have hb2 : (sp + 0x108#64).toNat + (tail.drop 16).length ≤ 2 ^ 64 := by
    rw [show sp + 0x108#64 = (sp + 0xf0#64) + 24#64 by rw [BitVec.add_assoc]; rfl,
        BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega), List.length_drop]; omega
  have hb3 : (sp + 0x110#64).toNat + (tail.drop 24).length ≤ 2 ^ 64 := by
    rw [show sp + 0x110#64 = (sp + 0xf0#64) + 32#64 by rw [BitVec.add_assoc]; rfl,
        BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega), List.length_drop]; omega
  have s0 := split_pts_8 (sp + 0xf8#64) tail (by omega) hb0
  have s1 := split_pts_8 (sp + 0x100#64) (tail.drop 8) (by simp; omega) hb1
  have s2 := split_pts_8 (sp + 0x108#64) (tail.drop 16) (by simp; omega) hb2
  have s3 := split_pts_8 (sp + 0x110#64) (tail.drop 24) (by simp; omega) hb3
  rw [BitVec.add_assoc, show (0xf8#64 + 8#64 : BitVec 64) = 0x100#64 from rfl] at s0
  rw [List.drop_drop, show 8 + 8 = 16 from rfl, BitVec.add_assoc, show (0x100#64 + 8#64 : BitVec 64) = 0x108#64 from rfl] at s1
  rw [List.drop_drop, show 16 + 8 = 24 from rfl, BitVec.add_assoc, show (0x108#64 + 8#64 : BitVec 64) = 0x110#64 from rfl] at s2
  rw [List.drop_drop, show 24 + 8 = 32 from rfl, BitVec.add_assoc, show (0x110#64 + 8#64 : BitVec 64) = 0x118#64 from rfl] at s3
  rw [hf8, s0, s1, s2, s3]

section DropAuth

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx .linear heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

private theorem c2s_at_780 (mErr : V1State) (sendingCt2 : Option PolynomialEncoder)
    (errPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr) (rb0 rb780 : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hs2 : rb780.sp = rb0.sp - 0x330#64) (hx21_2 : rb780.x21 = errPtr)
    (hsimd2 : SimdPreserved rb0 rb780)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x780#64)
      (ctx ∗ regsOwn rb780 ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        OptPolyEncoderPBOwn block (sp + 0xf0#64) .full sendingCt2 ∗
        ptsToUninit (sp + 0x128#64) 0x38 ∗
        ptsToU64 (sp + 0x160#64) .full msgPtr ∗
        ptsToUninit (sp + 0x168#64) 0x168 ∗
        SavedFrameV1 sp rb0 ∗ V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block errPtr 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1
  have hv790 := veneerAt_of_all deps.h_ven_v1 (off := 0x790)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed_pe : deps.dropPolyEncStack ≤ deps.calleeStackU := (hstk.2.2.2.2.1 rfl)
  have hrb2 : rb780 = { rb780 with sp := sp, x21 := errPtr } := by
    cases rb780; dsimp only [sp] at *; rw [hs2, hx21_2]
  conv in regsOwn _ => rw [hrb2]
  have hm_2d0 :
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x38 ∗
       ptsToUninit (sp + 0x128#64) 0x38 ∗
       ptsToU64 (sp + 0x160#64) .full msgPtr ∗ ptsToUninit (sp + 0x168#64) 0x168) ⊢
        |==> ptsToUninit sp 0x2d0 := by
    have m0 := ptsToUninit_merge_step (base := sp) (m := 0xf0) (n := 0x38) (by omega)
    have m1 := ptsToUninit_merge_step (base := sp) (m := 0x128) (n := 0x38) (by omega)
    have m2 := ptsToUninit_merge_step (base := sp) (m := 0x160) (n := 8) (by omega)
    have m3 := ptsToUninit_merge_step (base := sp) (m := 0x168) (n := 0x168) (by omega)
    rw [show (0xf0 + 0x38 : Nat) = 0x128 from rfl] at m0
    rw [show (0x128 + 0x38 : Nat) = 0x160 from rfl] at m1
    rw [show (0x160 + 8 : Nat) = 0x168 from rfl] at m2
    rw [show (0x168 + 0x168 : Nat) = 0x2d0 from rfl] at m3
    rw [← sepConj_assoc, m0, ← sepConj_assoc, m1]
    exact Entails.trans (bupd_frame_left _ (bupd_frame_right _ (u64_to_uninit (sp + 0x160#64) msgPtr)))
      (bupd_mono (by rw [← sepConj_assoc, m2, m3]; exact Entails.rfl))
  rcases henc : sendingCt2 with _ | enc
  · dsimp only [OptPolyEncoderPBOwn]; sym_open_inv as ⟨tail⟩
    have hb_38 : (sp + 0xf0#64).toNat + 0x38 ≤ 2 ^ 64 := ‹_›
    have htail48 : tail.length = 48 := ‹_›
    sym_steps to 0xa8c; sym_bind_regs rba8c
    apply Reaches.bupd_left
    · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToUninit sp 0xf0 ∗
         (ptsToU64 (sp + 0xf0#64) .full vecNoneNicheWord ∗ ptsTo ((sp + 0xf0#64) + 8#64) .full tail) ∗
         ptsToUninit (sp + 0x128#64) 0x38 ∗
         ptsToU64 (sp + 0x160#64) .full msgPtr ∗ ptsToUninit (sp + 0x168#64) 0x168) ∗ _)
      apply bupd_frame_right
      exact Entails.trans (bupd_frame_left _ (bupd_frame_right _
        (niche_none_to_uninit (sp + 0xf0#64) vecNoneNicheWord tail 0x38 (by omega) hb_38)))
        (Entails.trans (bupd_mono hm_2d0) (Entails.of_eq (bupd_trans _)))
    · exact Reaches.mono_pre (by dsimp only [rba8c, sp]; sep_perm)
        (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          mErr pa sa e rb0 rba8c hmm hsp0 hsp_b rfl (hsimd2.of_step rba8c) hp_step hs_step hpa' hsa')
  · dsimp only [OptPolyEncoderPBOwn]
    sep_rw [polyEncoderPBOwn_peek_word0 block (sp + 0xf0#64) enc]
    sym_open_inv as ⟨w_pe, Rest_pe⟩
    have hb_38 : (sp + 0xf0#64).toNat + 0x38 ≤ 2 ^ 64 := ‹_›
    have hne_m1 : w_pe + 1#64 ≠ 0#64 := ‹_›
    have hre_pe : (ptsToU64 (sp + 0xf0#64) .full w_pe ∗ Rest_pe) ⊢
        PolynomialEncoderPBOwn block (sp + 0xf0#64) .full enc := ‹_›
    sym_steps to 0x788; sym_branch hcmn
    · exfalso; exact hne_m1 (eq_of_beq hcmn)
    · sym_steps to 0x790
      sep_rw [hre_pe]
      sym_call (drop_no_refund_u_ok deps.codec (deps.drop_poly_enc_ok rfl (sp + 0xf0#64) enc pa sa))
      sym_steps to 0xa8c; sym_bind_regs rba8c
      apply Reaches.bupd_left
      · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x38 ∗
           ptsToUninit (sp + 0x128#64) 0x38 ∗
           ptsToU64 (sp + 0x160#64) .full msgPtr ∗ ptsToUninit (sp + 0x168#64) 0x168) ∗ _)
        exact bupd_frame_right _ hm_2d0
      · exact Reaches.mono_pre (by dsimp only [rba8c, sp]; sep_perm)
          (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            mErr pa sa e rb0 rba8c hmm hsp0 hsp_b rfl (hsimd2.of_sym_call rba8c hcs)
            hp_step hs_step hpa' hsa')

private theorem c2s_at_76c (mErr : V1State) (sendingCt2 : Option PolynomialEncoder)
    (cap2 : Nat) (ptr2 : BitVec 64) (macKey : List (BitVec 8)) (epoch errPtr : BitVec 64)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb76c : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hle2 : macKey.length ≤ cap2) (hcap2_63 : cap2 < 2 ^ 63)
    (hptr2_ne : ptr2 ≠ 0#64) (hb_ptr2 : ptr2.toNat + cap2 ≤ 2 ^ 64)
    (hs1 : rb76c.sp = rb0.sp - 0x330#64) (hx21_1 : rb76c.x21 = errPtr)
    (hsimd1 : SimdPreserved rb0 rb76c)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x76c#64)
      (ctx ∗ regsOwn rb76c ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        OptPolyEncoderPBOwn block (sp + 0xf0#64) .full sendingCt2 ∗
        ptsToUninit (sp + 0x128#64) 24 ∗
        ptsToU64 (sp + 0x140#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (sp + 0x148#64) .full ptr2 ∗
        ptsToU64 (sp + 0x150#64) .full (BitVec.ofNat 64 macKey.length) ∗
        (if cap2 = 0 then emp else ptsTo ptr2 .full macKey ∗
           ptsToUninit (ptr2 + BitVec.ofNat 64 macKey.length) (cap2 - macKey.length) ∗ block ptr2 cap2) ∗
        ptsToU64 (sp + 0x158#64) .full epoch ∗
        ptsToU64 (sp + 0x160#64) .full msgPtr ∗ ptsToUninit (sp + 0x168#64) 0x168 ∗
        SavedFrameV1 sp rb0 ∗ V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block errPtr 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1
  have hv77c := veneerAt_of_all deps.h_ven_v1 (off := 0x77c)
  have hstk := deps.calleeStackU_bounds; have hbstk := deps.codec.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed_free : deps.codec.freeStack ≤ deps.calleeStackU := Nat.le_trans hbstk.2.2.2.1 (hstk.2.2.2.1 rfl)
  have hm56_3 : (ptsToUninit (sp + 0x128#64) 24 ∗ ptsToUninit (sp + 0x140#64) 24 ∗
      ptsToUninit (sp + 0x158#64) 8) = ptsToUninit (sp + 0x128#64) 0x38 := by
    have m0 := ptsToUninit_merge_step (base := sp + 0x128#64) (m := 24) (n := 24) (by omega)
    have m1 := ptsToUninit_merge_step (base := sp + 0x128#64) (m := 48) (n := 8) (by omega)
    rw [BitVec.add_assoc, show (0x128#64 + BitVec.ofNat 64 24) = 0x140#64 from rfl] at m0
    rw [BitVec.add_assoc, show (0x128#64 + BitVec.ofNat 64 48) = 0x158#64 from rfl] at m1
    rw [← sepConj_assoc, m0, m1]
  have hrb1 : rb76c = { rb76c with sp := sp, x21 := errPtr } := by
    cases rb76c; dsimp only [sp] at *; rw [hs1, hx21_1]
  conv in regsOwn _ => rw [hrb1]
  sym_steps to 0x770; sym_branch hcbz2
  · have hc2 : cap2 = 0 := ofNat_eq_zero_of_lt (by omega) (beq_iff_eq.mp hcbz2)
    subst hc2; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rb780
    have hu2 := hdr24_to_uninit (sp + 0x140#64) 0#64 ptr2 (BitVec.ofNat 64 macKey.length)
    rw [show (sp + 0x140#64) + 8#64 = sp + 0x148#64 by rw [BitVec.add_assoc]; rfl,
        show (sp + 0x140#64) + 16#64 = sp + 0x150#64 by rw [BitVec.add_assoc]; rfl] at hu2
    apply Reaches.bupd_left
    · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToUninit (sp + 0x128#64) 24 ∗
         (ptsToU64 (sp + 0x140#64) .full 0#64 ∗ ptsToU64 (sp + 0x148#64) .full ptr2 ∗
          ptsToU64 (sp + 0x150#64) .full (BitVec.ofNat 64 macKey.length)) ∗
         ptsToU64 (sp + 0x158#64) .full epoch) ∗ _)
      apply bupd_frame_right
      exact Entails.trans (bupd_frame_left _ (bupd_sep hu2 (u64_to_uninit (sp + 0x158#64) epoch)))
        (bupd_mono (Entails.of_eq hm56_3))
    · exact Reaches.mono_pre (by sep_perm)
        (c2s_at_780 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          mErr sendingCt2 errPtr pa sa e rb0 rb780 hmm hsp0 hsp_b rfl rfl (hsimd1.of_step rb780)
          hp_step hs_step hpa' hsa')
  · have hc2_ne : cap2 ≠ 0 := fun h0 => by subst h0; simp at hcbz2
    simp only [hc2_ne, ↓reduceIte]
    sym_steps to 0x77c; sym_bind_regs rbCall2
    have hu2 := vec_drop_to_uninit24 (sp + 0x140#64) cap2 ptr2 macKey hle2 hb_ptr2 hc2_ne
    rw [show (sp + 0x140#64) + 8#64 = sp + 0x148#64 by rw [BitVec.add_assoc]; rfl,
        show (sp + 0x140#64) + 16#64 = sp + 0x150#64 by rw [BitVec.add_assoc]; rfl] at hu2
    have hm56_p2 : (ptsToUninit (sp + 0x128#64) 24 ∗
        (ptsToUninit (sp + 0x140#64) 24 ∗ ptsToUninit ptr2 cap2) ∗
        ptsToUninit (sp + 0x158#64) 8) ⊢
        ptsToUninit (sp + 0x128#64) 0x38 ∗ ptsToUninit ptr2 cap2 := by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (sp + 0x128#64) 24 ∗ ptsToUninit (sp + 0x140#64) 24 ∗
         ptsToUninit (sp + 0x158#64) 8) ∗ ptsToUninit ptr2 cap2) ?_
      rw [hm56_3]; exact Entails.rfl
    apply Reaches.bupd_left
    · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToUninit (sp + 0x128#64) 24 ∗
         (ptsToU64 (sp + 0x140#64) .full (BitVec.ofNat 64 cap2) ∗
          ptsToU64 (sp + 0x148#64) .full ptr2 ∗
          ptsToU64 (sp + 0x150#64) .full (BitVec.ofNat 64 macKey.length) ∗
          ptsTo ptr2 .full macKey ∗
          ptsToUninit (ptr2 + BitVec.ofNat 64 macKey.length) (cap2 - macKey.length)) ∗
         ptsToU64 (sp + 0x158#64) .full epoch) ∗ _)
      apply bupd_frame_right
      exact Entails.trans (bupd_frame_left _ (bupd_sep hu2 (u64_to_uninit (sp + 0x158#64) epoch)))
        (bupd_mono hm56_p2)
    · sym_call (deps.codec.dealloc_ok rfl ptr2 cap2 pa sa)
      sym_bind_regs rb780
      exact Reaches.mono_pre (by sep_perm)
        (c2s_at_780 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          mErr sendingCt2 errPtr pa sa e rb0 rb780 hmm hsp0 hsp_b rfl rfl
          (hsimd1.of_sym_call rb780 hcs) hp_step hs_step hpa' hsa')

theorem v1_drop_c2s_748 (mErr : V1State) (c2sErr : V1State.Chunked.Ct2Sampled)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x748#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        ChunkedCt2SampledPBOwn block (sp + 0xf0#64) .full c2sErr ∗
        ptsToU64 (sp + 0x160#64) .full msgPtr ∗
        ptsToUninit (sp + 0x168#64) 0x168 ∗
        SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1
  have hv768 := veneerAt_of_all deps.h_ven_v1 (off := 0x768)
  have hstk := deps.calleeStackU_bounds; have hbstk := deps.codec.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed_free : deps.codec.freeStack ≤ deps.calleeStackU := Nat.le_trans hbstk.2.2.2.1 (hstk.2.2.2.1 rfl)
  dsimp only [ChunkedCt2SampledPBOwn]
  sym_open_inv
  have h128_eq : (sp + 0xf0#64) + 0x38#64 = sp + 0x128#64 := by simp only [BitVec.add_assoc]; rfl
  rw [h128_eq]
  have hrb_eq : rb = { rb with sp := sp } := by cases rb; dsimp only [sp] at hrb_sp ⊢; rw [hrb_sp]
  conv in regsOwn _ => rw [hrb_eq]
  rcases huc : c2sErr.uc with _ | u
  · dsimp only [OptUnchunkedCt2SentPBOwn]; sym_open_inv as ⟨tail⟩
    have hb_38 : (sp + 0x128#64).toNat + 0x38 ≤ 2 ^ 64 := ‹_›
    have htail48 : tail.length = 48 := ‹_›
    sym_steps to 0x780; sym_bind_regs rb780
    apply Reaches.bupd_left
    · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToU64 (sp + 0x128#64) .full nicheMinus2Word ∗ ptsTo ((sp + 0x128#64) + 8#64) .full tail) ∗ _)
      exact bupd_frame_right _ (niche_none_to_uninit (sp + 0x128#64) nicheMinus2Word tail 0x38 (by omega) hb_38)
    · exact Reaches.mono_pre (by sep_perm)
        (c2s_at_780 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          mErr c2sErr.sendingCt2 rb.x21 pa sa e rb0 rb780 hmm hsp0 hsp_b rfl rfl
          (hsimd.of_step rb780) hp_step hs_step hpa' hsa')
  · dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]; sym_open_inv
    have h158_eq : (sp + 0x128#64) + 0x30#64 = sp + 0x158#64 := by simp only [BitVec.add_assoc]; rfl
    rw [h158_eq]
    rcases hauth : u.auth with _ | a
    · dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv as ⟨tail⟩
      have hb_30 : (sp + 0x128#64).toNat + 48 ≤ 2 ^ 64 := ‹_›
      have htail40 : tail.length = 40 := ‹_›
      sym_steps to 0x780; sym_bind_regs rb780
      have hm56 : (ptsToUninit (sp + 0x128#64) 48 ∗ ptsToUninit (sp + 0x158#64) 8) =
          ptsToUninit (sp + 0x128#64) 0x38 := by
        have hm := ptsToUninit_merge_step (base := sp + 0x128#64) (m := 48) (n := 8) (by omega)
        rwa [BitVec.add_assoc, show (0x128#64 + BitVec.ofNat 64 48) = 0x158#64 from rfl] at hm
      apply Reaches.bupd_left
      · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          ((ptsToU64 (sp + 0x128#64) .full vecNoneNicheWord ∗ ptsTo ((sp + 0x128#64) + 8#64) .full tail) ∗
           ptsToU64 (sp + 0x158#64) .full u.epoch) ∗ _)
        exact bupd_frame_right _ (Entails.trans (bupd_sep
          (niche_none_to_uninit (sp + 0x128#64) vecNoneNicheWord tail 48 (by omega) hb_30)
          (u64_to_uninit (sp + 0x158#64) u.epoch))
          (bupd_mono (Entails.of_eq hm56)))
      · exact Reaches.mono_pre (by sep_perm)
          (c2s_at_780 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            mErr c2sErr.sendingCt2 rb.x21 pa sa e rb0 rb780 hmm hsp0 hsp_b rfl rfl
            (hsimd.of_step rb780) hp_step hs_step hpa' hsa')
    · dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, SpqrByteVecOwn]
      sym_open_inv as ⟨cap1, ptr1, cap2, ptr2⟩
      have hle1 : a.rootKey.length ≤ cap1 := ‹_›
      have hcap1_63 : cap1 < 2 ^ 63 := ‹_›
      have hptr1_ne : ptr1 ≠ 0#64 := ‹_›
      have hb_ptr1 : ptr1.toNat + cap1 ≤ 2 ^ 64 := ‹_›
      have hle2 : a.macKey.length ≤ cap2 := ‹_›
      have hcap2_63 : cap2 < 2 ^ 63 := ‹_›
      have hptr2_ne : ptr2 ≠ 0#64 := ‹_›
      have hb_ptr2 : ptr2.toNat + cap2 ≤ 2 ^ 64 := ‹_›
      have hne2 := cap_lt_pow63_add2_ne_zero hcap1_63
      have hne1 := cap_add_one_ne_zero hcap1_63
      have h130_eq : (sp + 0x128#64) + 8#64 = sp + 0x130#64 := by simp only [BitVec.add_assoc]; rfl
      have h138_eq : (sp + 0x128#64) + 16#64 = sp + 0x138#64 := by simp only [BitVec.add_assoc]; rfl
      have h140_eq : (sp + 0x128#64) + 0x18#64 = sp + 0x140#64 := by simp only [BitVec.add_assoc]; rfl
      have h148_eq : (sp + 0x128#64) + 0x18#64 + 8#64 = sp + 0x148#64 := by simp only [BitVec.add_assoc]; rfl
      have h150_eq : (sp + 0x128#64) + 0x18#64 + 16#64 = sp + 0x150#64 := by simp only [BitVec.add_assoc]; rfl
      rw [h130_eq, h138_eq, h148_eq, h150_eq, h140_eq]
      simp only [↓reduceIte]
      sym_steps to 0x750; sym_branch hcmn2
      · exfalso; exact hne2 (eq_of_beq hcmn2)
      · sym_steps to 0x758; sym_branch hcmn1
        · exfalso; exact hne1 (eq_of_beq hcmn1)
        · sym_branch hcbz1
          · have hc1 : cap1 = 0 := ofNat_eq_zero_of_lt (by omega) (beq_iff_eq.mp hcbz1)
            subst hc1; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rb76c
            have hu1 := hdr24_to_uninit (sp + 0x128#64) 0#64 ptr1 (BitVec.ofNat 64 a.rootKey.length)
            rw [h130_eq, h138_eq] at hu1
            apply Reaches.bupd_left
            · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
                (ptsToU64 (sp + 0x128#64) .full 0#64 ∗ ptsToU64 (sp + 0x130#64) .full ptr1 ∗
                 ptsToU64 (sp + 0x138#64) .full (BitVec.ofNat 64 a.rootKey.length)) ∗ _)
              exact bupd_frame_right _ hu1
            · exact Reaches.mono_pre (by sep_perm)
                (c2s_at_76c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
                  mErr c2sErr.sendingCt2 cap2 ptr2 a.macKey u.epoch rb.x21 pa sa e rb0 rb76c
                  hmm hsp0 hsp_b hle2 hcap2_63 hptr2_ne hb_ptr2 rfl rfl
                  (hsimd.of_step rb76c) hp_step hs_step hpa' hsa')
          · have hc1_ne : cap1 ≠ 0 := fun h0 => by subst h0; simp at hcbz1
            simp only [hc1_ne, ↓reduceIte]
            sym_steps to 0x768; sym_bind_regs rbCall1
            have hu1 := vec_drop_to_uninit24 (sp + 0x128#64) cap1 ptr1 a.rootKey hle1 hb_ptr1 hc1_ne
            rw [h130_eq, h138_eq] at hu1
            apply Reaches.bupd_left
            · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
                (ptsToU64 (sp + 0x128#64) .full (BitVec.ofNat 64 cap1) ∗
                 ptsToU64 (sp + 0x130#64) .full ptr1 ∗
                 ptsToU64 (sp + 0x138#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
                 ptsTo ptr1 .full a.rootKey ∗
                 ptsToUninit (ptr1 + BitVec.ofNat 64 a.rootKey.length) (cap1 - a.rootKey.length)) ∗ _)
              exact bupd_frame_right _ hu1
            · sym_call (deps.codec.dealloc_ok rfl ptr1 cap1 pa sa)
              sym_bind_regs rb76c
              exact Reaches.mono_pre (by sep_perm)
                (c2s_at_76c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
                  mErr c2sErr.sendingCt2 cap2 ptr2 a.macKey u.epoch rb.x21 pa sa e rb0 rb76c
                  hmm hsp0 hsp_b hle2 hcap2_63 hptr2_ne hb_ptr2 rfl rfl
                  (hsimd.of_sym_call rb76c hcs) hp_step hs_step hpa' hsa')

private theorem ku_at_a78 (mErr : V1State) (errPtr : BitVec 64)
    (pa sa : Nat) (e : DecodeErr) (rb0 rba78 : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hs2 : rba78.sp = rb0.sp - 0x330#64) (hx21_2 : rba78.x21 = errPtr)
    (hsimd2 : SimdPreserved rb0 rba78)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xa78#64)
      (ctx ∗ regsOwn rba78 ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x2d0 ∗ SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block errPtr 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hrb2 : rba78 = { rba78 with sp := sp, x21 := errPtr } := by
    cases rba78; dsimp only [sp] at *; rw [hs2, hx21_2]
  conv in regsOwn _ => rw [hrb2]
  sym_steps to 0xa8c; sym_bind_regs rba8c
  exact Reaches.mono_pre (by dsimp only [rba8c, sp]; sep_perm)
    (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      mErr pa sa e rb0 rba8c hmm hsp0 hsp_b rfl (hsimd2.of_step rba8c) hp_step hs_step hpa' hsa')

private theorem ku_at_608 (mErr : V1State) (cap2 : Nat) (ptr2 : BitVec 64)
    (macKey : List (BitVec 8)) (epoch errPtr : BitVec 64)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb608 : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hle2 : macKey.length ≤ cap2) (hcap2_63 : cap2 < 2 ^ 63)
    (hptr2_ne : ptr2 ≠ 0#64) (hb_ptr2 : ptr2.toNat + cap2 ≤ 2 ^ 64)
    (hs1 : rb608.sp = rb0.sp - 0x330#64) (hx21_1 : rb608.x21 = errPtr)
    (hx22_1 : rb608.x22 = BitVec.ofNat 64 cap2) (hx23_1 : rb608.x23 = ptr2)
    (hsimd1 : SimdPreserved rb0 rb608)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x608#64)
      (ctx ∗ regsOwn rb608 ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        ptsToUninit (sp + 0xf0#64) 24 ∗
        ptsToU64 (sp + 0x108#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (sp + 0x110#64) .full ptr2 ∗
        ptsToU64 (sp + 0x118#64) .full (BitVec.ofNat 64 macKey.length) ∗
        (if cap2 = 0 then emp else ptsTo ptr2 .full macKey ∗
           ptsToUninit (ptr2 + BitVec.ofNat 64 macKey.length) (cap2 - macKey.length) ∗ block ptr2 cap2) ∗
        ptsToU64 (sp + 0x120#64) .full epoch ∗
        ptsToUninit (sp + 0x128#64) 0x1a8 ∗
        SavedFrameV1 sp rb0 ∗ V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block errPtr 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1
  have hv618 := veneerAt_of_all deps.h_ven_v1 (off := 0x618)
  have hstk := deps.calleeStackU_bounds; have hbstk := deps.codec.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed_free : deps.codec.freeStack ≤ deps.calleeStackU := Nat.le_trans hbstk.2.2.2.1 (hstk.2.2.2.1 rfl)
  have hm_2d0 :
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x38 ∗ ptsToUninit (sp + 0x128#64) 0x1a8) =
      ptsToUninit sp 0x2d0 := by
    have m0 := ptsToUninit_merge_step (base := sp) (m := 0xf0) (n := 0x38) (by omega)
    have m1 := ptsToUninit_merge_step (base := sp) (m := 0x128) (n := 0x1a8) (by omega)
    rw [show (0xf0 + 0x38 : Nat) = 0x128 from rfl] at m0
    rw [show (0x128 + 0x1a8 : Nat) = 0x2d0 from rfl] at m1
    rw [← sepConj_assoc, m0, m1]
  have hm56_3 : (ptsToUninit (sp + 0xf0#64) 24 ∗ ptsToUninit (sp + 0x108#64) 24 ∗
      ptsToUninit (sp + 0x120#64) 8) = ptsToUninit (sp + 0xf0#64) 0x38 := by
    have m0 := ptsToUninit_merge_step (base := sp + 0xf0#64) (m := 24) (n := 24) (by omega)
    have m1 := ptsToUninit_merge_step (base := sp + 0xf0#64) (m := 48) (n := 8) (by omega)
    rw [BitVec.add_assoc, show (0xf0#64 + BitVec.ofNat 64 24) = 0x108#64 from rfl] at m0
    rw [BitVec.add_assoc, show (0xf0#64 + BitVec.ofNat 64 48) = 0x120#64 from rfl] at m1
    rw [← sepConj_assoc, m0, m1]
  have hrb1 : rb608 = { rb608 with sp := sp, x21 := errPtr, x22 := BitVec.ofNat 64 cap2, x23 := ptr2 } := by
    cases rb608; dsimp only [sp] at *; rw [hs1, hx21_1, hx22_1, hx23_1]
  conv in regsOwn _ => rw [hrb1]
  sym_branch hcbz2
  · have hc2 : cap2 = 0 := ofNat_eq_zero_of_lt (by omega) (beq_iff_eq.mp hcbz2)
    subst hc2; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rba78
    have hu2 := hdr24_to_uninit (sp + 0x108#64) 0#64 ptr2 (BitVec.ofNat 64 macKey.length)
    rw [show (sp + 0x108#64) + 8#64 = sp + 0x110#64 by rw [BitVec.add_assoc]; rfl,
        show (sp + 0x108#64) + 16#64 = sp + 0x118#64 by rw [BitVec.add_assoc]; rfl] at hu2
    apply Reaches.bupd_left
    · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToUninit sp 0xf0 ∗
         (ptsToUninit (sp + 0xf0#64) 24 ∗
          (ptsToU64 (sp + 0x108#64) .full 0#64 ∗ ptsToU64 (sp + 0x110#64) .full ptr2 ∗
           ptsToU64 (sp + 0x118#64) .full (BitVec.ofNat 64 macKey.length)) ∗
          ptsToU64 (sp + 0x120#64) .full epoch) ∗
         ptsToUninit (sp + 0x128#64) 0x1a8) ∗ _)
      apply bupd_frame_right
      exact Entails.trans (bupd_frame_left _ (bupd_frame_right _
        (Entails.trans (bupd_frame_left _ (bupd_sep hu2 (u64_to_uninit (sp + 0x120#64) epoch)))
          (bupd_mono (Entails.of_eq hm56_3)))))
        (bupd_mono (Entails.of_eq hm_2d0))
    · exact Reaches.mono_pre (by sep_perm)
        (ku_at_a78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          mErr errPtr pa sa e rb0 rba78 hmm hsp0 hsp_b rfl rfl
          (hsimd1.of_step rba78) hp_step hs_step hpa' hsa')
  · have hc2_ne : cap2 ≠ 0 := fun h0 => by subst h0; simp at hcbz2
    simp only [hc2_ne, ↓reduceIte]
    sym_steps to 0x618; sym_bind_regs rbCall2
    have hu2 := vec_drop_to_uninit24 (sp + 0x108#64) cap2 ptr2 macKey hle2 hb_ptr2 hc2_ne
    rw [show (sp + 0x108#64) + 8#64 = sp + 0x110#64 by rw [BitVec.add_assoc]; rfl,
        show (sp + 0x108#64) + 16#64 = sp + 0x118#64 by rw [BitVec.add_assoc]; rfl] at hu2
    have hm_2d0_p2 : (ptsToUninit sp 0xf0 ∗
        (ptsToUninit (sp + 0xf0#64) 24 ∗
         (ptsToUninit (sp + 0x108#64) 24 ∗ ptsToUninit ptr2 cap2) ∗
         ptsToUninit (sp + 0x120#64) 8) ∗
        ptsToUninit (sp + 0x128#64) 0x1a8) ⊢
        ptsToUninit sp 0x2d0 ∗ ptsToUninit ptr2 cap2 := by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit sp 0xf0 ∗
         (ptsToUninit (sp + 0xf0#64) 24 ∗ ptsToUninit (sp + 0x108#64) 24 ∗
          ptsToUninit (sp + 0x120#64) 8) ∗
         ptsToUninit (sp + 0x128#64) 0x1a8) ∗ ptsToUninit ptr2 cap2) ?_
      rw [hm56_3, hm_2d0]; exact Entails.rfl
    apply Reaches.bupd_left
    · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToUninit sp 0xf0 ∗
         (ptsToUninit (sp + 0xf0#64) 24 ∗
          (ptsToU64 (sp + 0x108#64) .full (BitVec.ofNat 64 cap2) ∗
           ptsToU64 (sp + 0x110#64) .full ptr2 ∗
           ptsToU64 (sp + 0x118#64) .full (BitVec.ofNat 64 macKey.length) ∗
           ptsTo ptr2 .full macKey ∗
           ptsToUninit (ptr2 + BitVec.ofNat 64 macKey.length) (cap2 - macKey.length)) ∗
          ptsToU64 (sp + 0x120#64) .full epoch) ∗
         ptsToUninit (sp + 0x128#64) 0x1a8) ∗ _)
      apply bupd_frame_right
      exact Entails.trans (bupd_frame_left _ (bupd_frame_right _
        (bupd_frame_left _ (bupd_sep hu2 (u64_to_uninit (sp + 0x120#64) epoch)))))
        (bupd_mono hm_2d0_p2)
    · sym_call (deps.codec.dealloc_ok rfl ptr2 cap2 pa sa)
      sym_steps to 0xa78; sym_bind_regs rba78
      exact Reaches.mono_pre (by sep_perm)
        (ku_at_a78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          mErr errPtr pa sa e rb0 rba78 hmm hsp0 hsp_b rfl rfl
          (hsimd1.of_sym_call rba78 hcs) hp_step hs_step hpa' hsa')

theorem v1_drop_ku_5d8_err (mErr : V1State) (kuErr : V1State.Chunked.KeysUnsampled)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x5d8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        ChunkedKeysUnsampledPBOwn block (sp + 0xf0#64) .full kuErr ∗
        ptsToUninit (sp + 0x128#64) 0x1a8 ∗
        SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x0 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1
  have hv604 := veneerAt_of_all deps.h_ven_v1 (off := 0x604)
  have hstk := deps.calleeStackU_bounds; have hbstk := deps.codec.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed_free : deps.codec.freeStack ≤ deps.calleeStackU := Nat.le_trans hbstk.2.2.2.1 (hstk.2.2.2.1 rfl)
  sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb.x0) (k := 3)]
  sym_open_inv
  have hx0_ne : rb.x0 ≠ 0#64 := ‹_›
  have hrb_eq : rb = { rb with sp := sp } := by cases rb; dsimp only [sp] at hrb_sp ⊢; rw [hrb_sp]
  conv in regsOwn _ => rw [hrb_eq]
  have hm_2d0 :
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x38 ∗ ptsToUninit (sp + 0x128#64) 0x1a8) =
      ptsToUninit sp 0x2d0 := by
    have m0 := ptsToUninit_merge_step (base := sp) (m := 0xf0) (n := 0x38) (by omega)
    have m1 := ptsToUninit_merge_step (base := sp) (m := 0x128) (n := 0x1a8) (by omega)
    rw [show (0xf0 + 0x38 : Nat) = 0x128 from rfl] at m0
    rw [show (0x128 + 0x1a8 : Nat) = 0x2d0 from rfl] at m1
    rw [← sepConj_assoc, m0, m1]
  dsimp only [ChunkedKeysUnsampledPBOwn]
  rcases huc : kuErr.uc with _ | u
  · dsimp only [OptUnchunkedKeysUnsampledPBOwn]; sym_open_inv as ⟨tail⟩
    have hb_38 : (sp + 0xf0#64).toNat + 0x38 ≤ 2 ^ 64 := ‹_›
    have htail48 : tail.length = 48 := ‹_›
    have hsplit_tail := split_ku_niche_tail sp tail (by omega) (by omega)
    sep_rw [Entails.of_eq hsplit_tail]
    sym_steps to 0x5e4; sym_branch hcbz0
    · exfalso; exact hx0_ne (eq_of_beq hcbz0)
    · sym_steps to 0xa78; sym_bind_regs rba78
      sep_rw [Entails.of_eq hsplit_tail.symm]
      apply Reaches.bupd_left
      · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit sp 0xf0 ∗
           (ptsToU64 (sp + 0xf0#64) .full nicheMinus2Word ∗ ptsTo ((sp + 0xf0#64) + 8#64) .full tail) ∗
           ptsToUninit (sp + 0x128#64) 0x1a8) ∗ _)
        exact bupd_frame_right _ (Entails.trans (bupd_frame_left _ (bupd_frame_right _
          (niche_none_to_uninit (sp + 0xf0#64) nicheMinus2Word tail 0x38 (by omega) hb_38)))
          (bupd_mono (Entails.of_eq hm_2d0)))
      · exact Reaches.mono_pre (by sep_perm)
          (ku_at_a78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            mErr rb.x0 pa sa e rb0 rba78 hmm hsp0 hsp_b rfl rfl
            (hsimd.of_step rba78) hp_step hs_step hpa' hsa')
  · dsimp only [OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn]; sym_open_inv
    have h120_eq : (sp + 0xf0#64) + 0x30#64 = sp + 0x120#64 := by simp only [BitVec.add_assoc]; rfl
    rw [h120_eq]
    rcases hauth : u.auth with _ | a
    · dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv as ⟨tail⟩
      have hb_30 : (sp + 0xf0#64).toNat + 48 ≤ 2 ^ 64 := ‹_›
      have htail40 : tail.length = 40 := ‹_›
      have hsplit_tail := split_ku_niche_tail sp tail (by omega) (by omega)
      sep_rw [Entails.of_eq hsplit_tail]
      sym_steps to 0x5e4; sym_branch hcbz0
      · exfalso; exact hx0_ne (eq_of_beq hcbz0)
      · sym_steps to 0xa78; sym_bind_regs rba78
        sep_rw [Entails.of_eq hsplit_tail.symm]
        have hm56 : (ptsToUninit (sp + 0xf0#64) 48 ∗ ptsToUninit (sp + 0x120#64) 8) =
            ptsToUninit (sp + 0xf0#64) 0x38 := by
          have hm := ptsToUninit_merge_step (base := sp + 0xf0#64) (m := 48) (n := 8) (by omega)
          rwa [BitVec.add_assoc, show (0xf0#64 + BitVec.ofNat 64 48) = 0x120#64 from rfl] at hm
        apply Reaches.bupd_left
        · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
            (ptsToUninit sp 0xf0 ∗
             ((ptsToU64 (sp + 0xf0#64) .full vecNoneNicheWord ∗ ptsTo ((sp + 0xf0#64) + 8#64) .full tail) ∗
              ptsToU64 (sp + 0x120#64) .full u.epoch) ∗
             ptsToUninit (sp + 0x128#64) 0x1a8) ∗ _)
          apply bupd_frame_right
          exact Entails.trans (bupd_frame_left _ (bupd_frame_right _
            (Entails.trans (bupd_sep
              (niche_none_to_uninit (sp + 0xf0#64) vecNoneNicheWord tail 48 (by omega) hb_30)
              (u64_to_uninit (sp + 0x120#64) u.epoch))
              (bupd_mono (Entails.of_eq hm56)))))
            (bupd_mono (Entails.of_eq hm_2d0))
        · exact Reaches.mono_pre (by sep_perm)
            (ku_at_a78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
              mErr rb.x0 pa sa e rb0 rba78 hmm hsp0 hsp_b rfl rfl
              (hsimd.of_step rba78) hp_step hs_step hpa' hsa')
    · dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, SpqrByteVecOwn]
      sym_open_inv as ⟨cap1, ptr1, cap2, ptr2⟩
      have hle1 : a.rootKey.length ≤ cap1 := ‹_›
      have hcap1_63 : cap1 < 2 ^ 63 := ‹_›
      have hptr1_ne : ptr1 ≠ 0#64 := ‹_›
      have hb_ptr1 : ptr1.toNat + cap1 ≤ 2 ^ 64 := ‹_›
      have hle2 : a.macKey.length ≤ cap2 := ‹_›
      have hcap2_63 : cap2 < 2 ^ 63 := ‹_›
      have hptr2_ne : ptr2 ≠ 0#64 := ‹_›
      have hb_ptr2 : ptr2.toNat + cap2 ≤ 2 ^ 64 := ‹_›
      have hf8_eq : (sp + 0xf0#64) + 8#64 = sp + 0xf8#64 := by simp only [BitVec.add_assoc]; rfl
      have h100_eq : (sp + 0xf0#64) + 16#64 = sp + 0x100#64 := by simp only [BitVec.add_assoc]; rfl
      have h108_eq : (sp + 0xf0#64) + 0x18#64 = sp + 0x108#64 := by simp only [BitVec.add_assoc]; rfl
      have h110_eq : (sp + 0xf0#64) + 0x18#64 + 8#64 = sp + 0x110#64 := by simp only [BitVec.add_assoc]; rfl
      have h118_eq : (sp + 0xf0#64) + 0x18#64 + 16#64 = sp + 0x118#64 := by simp only [BitVec.add_assoc]; rfl
      rw [hf8_eq, h100_eq, h110_eq, h118_eq, h108_eq]
      simp only [↓reduceIte]
      have hnot_ult := cap_lt_pow63_add2_not_ult2 hcap1_63
      sym_steps to 0x5e4; sym_branch hcbz0
      · exfalso; exact hx0_ne (eq_of_beq hcbz0)
      · sym_steps to 0x5f0; sym_branch hblo
        · exfalso
          simp only [BitVec.ult, BitVec.lt_def,
            decide_eq_true_eq, decide_eq_false_iff_not] at hblo hnot_ult
          exact hnot_ult (by omega)
        · sym_branch hcbz1
          · have hc1 : cap1 = 0 := ofNat_eq_zero_of_lt (by omega) (beq_iff_eq.mp hcbz1)
            subst hc1; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rb608
            have hu1 := hdr24_to_uninit (sp + 0xf0#64) 0#64 ptr1 (BitVec.ofNat 64 a.rootKey.length)
            rw [hf8_eq, h100_eq] at hu1
            apply Reaches.bupd_left
            · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
                (ptsToU64 (sp + 0xf0#64) .full 0#64 ∗ ptsToU64 (sp + 0xf8#64) .full ptr1 ∗
                 ptsToU64 (sp + 0x100#64) .full (BitVec.ofNat 64 a.rootKey.length)) ∗ _)
              exact bupd_frame_right _ hu1
            · exact Reaches.mono_pre (by sep_perm)
                (ku_at_608 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
                  mErr cap2 ptr2 a.macKey u.epoch rb.x0 pa sa e rb0 rb608
                  hmm hsp0 hsp_b hle2 hcap2_63 hptr2_ne hb_ptr2 rfl rfl rfl rfl
                  (hsimd.of_step rb608) hp_step hs_step hpa' hsa')
          · have hc1_ne : cap1 ≠ 0 := fun h0 => by subst h0; simp at hcbz1
            simp only [hc1_ne, ↓reduceIte]
            sym_steps to 0x604; sym_bind_regs rbCall1
            have hu1 := vec_drop_to_uninit24 (sp + 0xf0#64) cap1 ptr1 a.rootKey hle1 hb_ptr1 hc1_ne
            rw [hf8_eq, h100_eq] at hu1
            apply Reaches.bupd_left
            · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
                (ptsToU64 (sp + 0xf0#64) .full (BitVec.ofNat 64 cap1) ∗
                 ptsToU64 (sp + 0xf8#64) .full ptr1 ∗
                 ptsToU64 (sp + 0x100#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
                 ptsTo ptr1 .full a.rootKey ∗
                 ptsToUninit (ptr1 + BitVec.ofNat 64 a.rootKey.length) (cap1 - a.rootKey.length)) ∗ _)
              exact bupd_frame_right _ hu1
            · sym_call (deps.codec.dealloc_ok rfl ptr1 cap1 pa sa)
              sym_bind_regs rb608
              exact Reaches.mono_pre (by sep_perm)
                (ku_at_608 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
                  mErr cap2 ptr2 a.macKey u.epoch rb.x0 pa sa e rb0 rb608
                  hmm hsp0 hsp_b hle2 hcap2_63 hptr2_ne hb_ptr2 rfl rfl rfl rfl
                  (hsimd.of_sym_call rb608 hcs) hp_step hs_step hpa' hsa')

end DropAuth

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropAuth
