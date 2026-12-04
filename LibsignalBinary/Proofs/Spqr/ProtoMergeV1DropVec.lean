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

/-!
# SPQR v1.6.0 `V1State::merge` Inline `Vec<Vec<u8>>` Error-Drop Helpers (`ProtoMergeV1DropVec`)

Proves `0-sorry` symbolic execution lemmas for the shared outer deallocation block (`0x818..0x83c`),
inner `SpqrByteVecSliceOwn` deallocation loop (`0x3f0..0x410`), and inline error cleanup path for
`Chunked::Ct1Acknowledged` (`0x3bc..0x410`) inside `mergeV1StateAtom`, for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_merge_step
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_mono bupd_frame_l bupd_frame_r bupd_trans length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder V1State
  pbToProtoPolyEncoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (DecodeErr mergeMessage)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptProtoAuthenticatorOwn
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt1SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeV1StateAtom mergeV1StateJtAtom
  dropPolyEncoderPbAtom dropUnchunkedCt1SentEkReceivedPbAtom
  prostErrStepPhys prostErrStepSlots mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (unchunkedCt1Sent_eq_ct1SentEkReceived)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (V1MergeDepsU drop_no_refund_u_ok
  SimdPreserved SavedFrameV1 V1LoopRegs v1Regs_norm v1_sp_bounds v1Post v1_join_a8c_err)

/-! ## 1. Pure BitVec & Memory Bupd Helpers -/

theorem ofNat_eq_zero_of_lt {n : Nat} (hlt : n < 2 ^ 64)
    (heq : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have h := congrArg BitVec.toNat heq
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h

theorem bv_sub_one_eq {n : Nat} (hge : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn, h1]; exact hge),
      hn, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem bv_sub_one_ne_zero {n : Nat} (hge : 2 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 ≠ 0#64 := by
  rw [bv_sub_one_eq (by omega) hlt]
  intro heq
  have h0 := ofNat_eq_zero_of_lt (by omega) heq
  omega

theorem bupd_frame_right {P Q : SepProp} (R : SepProp) (h : P ⊢ |==> Q) :
    (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono_left R h) (bupd_frame_r Q R)

theorem bupd_frame_left (L : SepProp) {P Q : SepProp} (h : P ⊢ |==> Q) :
    (L ∗ P) ⊢ |==> (L ∗ Q) :=
  Entails.trans (sepConj_mono_right L h) (bupd_frame_l L Q)

theorem bupd_sep {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (Entails.trans (sepConj_mono h1 h2) (bupd_frame_r _ _))
    (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _)))

theorem u64_to_uninit (p : BitVec 64) (w : BitVec 64) :
    ptsToU64 p .full w ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64; simpa [length_leBytes64] using ptsTo_uninit_of_full p (leBytes64 w)

theorem hdr24_to_uninit (p : BitVec 64) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  have m0 := (ptsToUninit_merge_step (base := p) (m := 8) (n := 16) (by decide)).symm
  have m1 := (ptsToUninit_merge_step (base := p + 8#64) (m := 8) (n := 8) (by decide)).symm
  rw [show (8 + 16 : Nat) = 24 from rfl] at m0
  rw [BitVec.add_assoc, show (8#64 + BitVec.ofNat 64 8) = 16#64 from rfl] at m1
  have m1' : ptsToUninit (p + 8#64) 16 = ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 := m1
  have h12 := Entails.trans (bupd_sep (u64_to_uninit (p + 8#64) w1) (u64_to_uninit (p + 16#64) w2))
    (bupd_mono (Entails.of_eq m1'.symm))
  exact Entails.trans (bupd_sep (u64_to_uninit p w0) h12) (bupd_mono (Entails.of_eq m0.symm))

theorem niche_none_to_uninit (p : BitVec 64) (w : BitVec 64) (tail : List (BitVec 8))
    (sz : Nat) (hsz : 8 + tail.length = sz) (hb : p.toNat + sz ≤ 2 ^ 64) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p sz := by
  have hjoin : (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 w ++ tail) := by
    unfold ptsToU64
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := tail)
      (by rw [length_leBytes64]; omega)
    rw [length_leBytes64] at h; exact h.symm
  rw [hjoin]
  have hlen : (leBytes64 w ++ tail).length = sz := by rw [List.length_append, length_leBytes64, hsz]
  simpa [hlen] using ptsTo_uninit_of_full p (leBytes64 w ++ tail)

theorem polyDec_tail16_to_uninit (p : BitVec 64) (a b : BitVec 32) (c : BitVec 8)
    (pad : List (BitVec 8)) (hpad : pad.length = 7) :
    (ptsToU32 (p + 0x18#64) .full a ∗ ptsToU32 (p + 0x1c#64) .full b ∗
     ptsToU8 (p + 0x20#64) .full c ∗ ptsTo (p + 0x21#64) .full pad) ⊢
      |==> ptsToUninit (p + 0x18#64) 16 := by
  have m0 := (ptsToUninit_merge_step (base := p + 0x18#64) (m := 4) (n := 12) (by decide)).symm
  have m1 := (ptsToUninit_merge_step (base := p + 0x1c#64) (m := 4) (n := 8) (by decide)).symm
  have m2 := (ptsToUninit_merge_step (base := p + 0x20#64) (m := 1) (n := 7) (by decide)).symm
  rw [BitVec.add_assoc, show (0x18#64 + BitVec.ofNat 64 4) = 0x1c#64 from rfl,
      show (4 + 12 : Nat) = 16 from rfl] at m0
  rw [BitVec.add_assoc, show (0x1c#64 + BitVec.ofNat 64 4) = 0x20#64 from rfl,
      show (4 + 8 : Nat) = 12 from rfl] at m1
  rw [BitVec.add_assoc, show (0x20#64 + BitVec.ofNat 64 1) = 0x21#64 from rfl,
      show (1 + 7 : Nat) = 8 from rfl] at m2
  have u0 : ptsToU32 (p + 0x18#64) .full a ⊢ |==> ptsToUninit (p + 0x18#64) 4 := by
    unfold ptsToU32; simpa [Carbon.length_leBytes32] using ptsTo_uninit_of_full (p + 0x18#64) (leBytes32 a)
  have u1 : ptsToU32 (p + 0x1c#64) .full b ⊢ |==> ptsToUninit (p + 0x1c#64) 4 := by
    unfold ptsToU32; simpa [Carbon.length_leBytes32] using ptsTo_uninit_of_full (p + 0x1c#64) (leBytes32 b)
  have u2 : ptsToU8 (p + 0x20#64) .full c ⊢ |==> ptsToUninit (p + 0x20#64) 1 := by
    unfold ptsToU8; simpa using ptsTo_uninit_of_full (p + 0x20#64) [c]
  have u3 : ptsTo (p + 0x21#64) .full pad ⊢ |==> ptsToUninit (p + 0x21#64) 7 := by
    simpa [hpad] using ptsTo_uninit_of_full (p + 0x21#64) pad
  have u23 := Entails.trans (bupd_sep u2 u3) (bupd_mono (Entails.of_eq m2.symm))
  have u123 := Entails.trans (bupd_sep u1 u23) (bupd_mono (Entails.of_eq m1.symm))
  exact Entails.trans (bupd_sep u0 u123) (bupd_mono (Entails.of_eq m0.symm))

theorem polyEncoderPBOwn_peek_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolynomialEncoder) :
    PolynomialEncoderPBOwn block ptr .full enc ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ w + 1#64 ≠ 0#64 ∧
          ((ptsToU64 ptr .full w ∗ Rest) ⊢ PolynomialEncoderPBOwn block ptr .full enc)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  unfold PolynomialEncoderPBOwn Defs.ProtoPolyEncoderOwn
  apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; intro ⟨hb38, hpad4⟩
  conv_lhs => enter [1]; unfold SpqrNestedByteVecOwn
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
  rw [sepConj_assoc]
  let pe := pbToProtoPolyEncoder enc
  let Rest : SepProp :=
    (ptsToU64 (ptr + 8#64) .full bufPtr ∗
     ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 pe.pts.length) ∗
     if cap = 0 then emp
     else SpqrByteVecSliceOwn block bufPtr .full pe.pts ∗
       if Dfrac.full = Dfrac.full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (pe.pts.length * 24)) ((cap - pe.pts.length) * 24) ∗
         block bufPtr (cap * 24)
       else emp) ∗
    SpqrNestedByteVecOwn block (ptr + 24#64) .full pe.polys ∗
    ptsToU32 (ptr + 48#64) .full pe.idx ∗
    ptsTo (ptr + 52#64) .full pad
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
  refine Entails.trans ?_ (sepExists_intro _ Rest)
  refine pure_sepConj_intro_left ⟨hb38, cap_add_one_ne_zero (by omega), ?_⟩ Entails.rfl
  dsimp only [Rest]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hb38, hpad4⟩ ?_
  rw [← sepConj_assoc]
  apply sepConj_mono_left
  unfold SpqrNestedByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left hp Entails.rfl

theorem unchunkedCSER_peek_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) :
    UnchunkedCt1SentEkReceivedPBOwn block ptr .full u ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜ptr.toNat + 0x80 ≤ 2 ^ 64 ∧ w + 1#64 ≠ 0#64 ∧
          ((ptsToU64 ptr .full w ∗ Rest) ⊢ UnchunkedCt1SentEkReceivedPBOwn block ptr .full u)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  unfold UnchunkedCt1SentEkReceivedPBOwn
  apply pure_sepConj_elim_left; intro hb80
  conv_lhs => enter [1]; unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
  rw [sepConj_assoc]
  let Rest : SepProp :=
    (ptsToU64 (ptr + 8#64) .full bufPtr ∗
     ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 u.es.length) ∗
     if cap = 0 then emp
     else ptsTo bufPtr .full u.es ∗
       if Dfrac.full = Dfrac.full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 u.es.length) (cap - u.es.length) ∗
         block bufPtr cap
       else emp) ∗
    SpqrByteVecOwn block (ptr + 0x18#64) .full u.ek ∗
    SpqrByteVecOwn block (ptr + 0x30#64) .full u.ct1 ∗
    OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
    ptsToU64 (ptr + 0x78#64) .full u.epoch
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
  refine Entails.trans ?_ (sepExists_intro _ Rest)
  refine pure_sepConj_intro_left ⟨hb80, cap_add_one_ne_zero hp.2.2.1, ?_⟩ Entails.rfl
  dsimp only [Rest]
  refine pure_sepConj_intro_left hb80 ?_
  rw [← sepConj_assoc]
  apply sepConj_mono_left
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left hp Entails.rfl

/-! ## 2. Outer `0x818` Dealloc, Inner Slice Loop (`0x3fc`), & `0x3bc` -/

section DropVec

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx .linear heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

theorem v1_drop_a84_err (mErr : V1State) (endLen pa sa : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xa84#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  let _ := endLen
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hrb_eq : rb = { rb with sp := rb0.sp - 0x330#64 } := by cases rb; dsimp only at *; rw [hrb_sp]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xa8c; sym_bind_regs rba8c
  exact Reaches.mono_pre (by dsimp only [rba8c]; sep_perm)
    (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail mErr
      pa sa e rb0 rba8c hmm hsp0 hsp_b rfl (hsimd.of_step rba8c) hp_step hs_step hpa' hsa')

theorem v1_drop_outer_818 (mErr : V1State) (bufPtr : BitVec 64) (cap endLen pa sa : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hcap_lt : cap * 24 < 2 ^ 63) (hbuf_ne : bufPtr ≠ 0#64)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hx22 : rb.x22 = bufPtr) (hx23 : rb.x23 = BitVec.ofNat 64 cap)
    (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x818#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (cap * 24) ∗ block bufPtr (cap * 24)) ∗
        heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1; have hv838 := veneerAt_of_all deps.h_ven_v1 (off := 0x838)
  have hstk := deps.calleeStackU_bounds; have hbstk := deps.codec.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed_free : deps.codec.freeStack ≤ deps.calleeStackU := Nat.le_trans hbstk.2.2.2.1 (hstk.2.2.2.1 rfl)
  have hrb_eq : rb = { rb with sp := rb0.sp - 0x330#64, x22 := bufPtr, x23 := BitVec.ofNat 64 cap } := by
    cases rb; dsimp only at *; rw [hrb_sp, hx22, hx23]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x824; sym_branch hcbz
  · have hcap0 : cap = 0 := ofNat_eq_zero_of_lt (by omega) (beq_iff_eq.mp hcbz)
    subst hcap0; simp only [↓reduceIte, emp_sepConj]
    sym_bind_regs rba84
    exact Reaches.mono_pre (by dsimp only [rba84]; sep_perm)
      (v1_drop_a84_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        mErr endLen pa sa e rb0 rba84 hmm hsp0 hsp_b rfl (hsimd.of_step rba84) hp_step hs_step hpa' hsa')
  · have hcap_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
    simp only [hcap_ne, ↓reduceIte]
    sym_steps to 0x838
    sym_call (deps.codec.dealloc_ok rfl bufPtr (cap * 24) pa sa)
    sym_steps to 0xa84; sym_bind_regs rba84
    exact Reaches.mono_pre (by dsimp only [rba84]; sep_perm)
      (v1_drop_a84_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        mErr endLen pa sa e rb0 rba84 hmm hsp0 hsp_b rfl
        (hsimd.of_sym_call rba84 hcs) hp_step hs_step hpa' hsa')

theorem drop_one_vec_bupd (elemPtr : BitVec 64) (cap_e : Nat) (ptr_e : BitVec 64)
    (elem : List (BitVec 8)) (hle : elem.length ≤ cap_e) (hb_p : ptr_e.toNat + cap_e ≤ 2 ^ 64)
    (hc0 : cap_e ≠ 0) :
    (ptsToU64 elemPtr .full (BitVec.ofNat 64 cap_e) ∗
     ptsToU64 (elemPtr + 8#64) .full ptr_e ∗
     ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 elem.length) ∗
     ptsTo ptr_e .full elem ∗
     ptsToUninit (ptr_e + BitVec.ofNat 64 elem.length) (cap_e - elem.length)) ⊢
      |==> (ptsToUninit elemPtr 24 ∗ ptsToUninit ptr_e cap_e) := by
  let _ := hc0
  have h1 := hdr24_to_uninit elemPtr (BitVec.ofNat 64 cap_e) ptr_e (BitVec.ofNat 64 elem.length)
  have h2 : (ptsTo ptr_e .full elem ∗
      ptsToUninit (ptr_e + BitVec.ofNat 64 elem.length) (cap_e - elem.length)) ⊢
        |==> ptsToUninit ptr_e cap_e := by
    have hm := ptsToUninit_merge_step (base := ptr_e) (m := elem.length) (n := cap_e - elem.length)
      (by omega)
    rw [show elem.length + (cap_e - elem.length) = cap_e by omega] at hm
    exact Entails.trans (bupd_frame_right _ (ptsTo_uninit_of_full ptr_e elem)) (bupd_mono (Entails.of_eq hm))
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 elemPtr .full (BitVec.ofNat 64 cap_e) ∗
     ptsToU64 (elemPtr + 8#64) .full ptr_e ∗
     ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 elem.length)) ∗
    (ptsTo ptr_e .full elem ∗
     ptsToUninit (ptr_e + BitVec.ofNat 64 elem.length) (cap_e - elem.length))) ?_
  exact bupd_sep h1 h2

private theorem v1_drop_slice_loop_3fc (mErr : V1State) (bufPtr : BitVec 64) (cap endLen pa sa : Nat)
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
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x3fc#64)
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
    have _hcode := deps.h_code_v1; have hv40c := veneerAt_of_all deps.h_ven_v1 (off := 0x40c)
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
    have h_step3f0 : ∀ (rb3f0 : MachineRegs),
        rb3f0.sp = rb0.sp - 0x330#64 → rb3f0.x21 = rb.x21 → rb3f0.x22 = bufPtr →
        rb3f0.x23 = BitVec.ofNat 64 cap → rb3f0.x24 = BitVec.ofNat 64 (elem :: rest).length →
        rb3f0.x25 = elemPtr + 8#64 → SimdPreserved rb0 rb3f0 →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x3f0#64)
          (ctx ∗ regsOwn rb3f0 ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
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
      intro rb3f0 hs3 hx21_3 hx22_3 hx23_3 hx24_3 hx25_3 hsimd3
      have hrb3 : rb3f0 =
          { rb3f0 with
            sp := rb0.sp - 0x330#64, x21 := rb.x21, x22 := bufPtr, x23 := BitVec.ofNat 64 cap,
            x24 := BitVec.ofNat 64 (elem :: rest).length, x25 := elemPtr + 8#64 } := by
        cases rb3f0; dsimp only at *; rw [hs3, hx21_3, hx22_3, hx23_3, hx24_3, hx25_3]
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
        sym_steps to 0x3f8; sym_branch hbeq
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
      sym_bind_regs rb3f0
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
          (h_step3f0 rb3f0 rfl rfl rfl rfl rfl rfl (hsimd.of_step rb3f0))
    · have hc_ne : cap_e ≠ 0 := fun h0 => by subst h0; simp at hcbz_e
      simp only [hc_ne, ↓reduceIte]
      sym_steps to 0x40c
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
        sym_steps to 0x3f0; sym_bind_regs rb3f0
        exact Reaches.mono_pre (by sep_perm)
          (h_step3f0 rb3f0 rfl rfl rfl rfl rfl rfl (hsimd.of_sym_call rb3f0 hcs))

theorem v1_drop_ca_3bc (mErr : V1State) (caErr : V1State.Chunked.Ct1Acknowledged)
    (endLen pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x3bc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0xf0 ∗
        ChunkedCt1AcknowledgedPBOwn block (sp + 0xf0#64) .full caErr ∗
        ptsToU64 (sp + 0x198#64) .full msgPtr ∗
        ptsToUninit (sp + 0x1a0#64) 0x130 ∗
        SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1; have hv3cc := veneerAt_of_all deps.h_ven_v1 (off := 0x3cc)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, _, _, hb_f0, hal_f0, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed_uc : deps.dropChunkedStack ≤ deps.calleeStackU := (hstk.2.2.2.2.2 rfl)
  dsimp only [ChunkedCt1AcknowledgedPBOwn]
  sym_open_inv
  have h170_eq : (sp + 0xf0#64) + 0x80#64 = sp + 0x170#64 := by bv_omega
  rw [h170_eq]
  have h_at3d0 : ∀ (rb3d0 : MachineRegs),
      rb3d0.sp = sp → rb3d0.x21 = rb.x21 → SimdPreserved rb0 rb3d0 →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x3d0#64)
        (ctx ∗ regsOwn rb3d0 ∗ StackBelow sp deps.calleeStackU ∗
          ptsToUninit sp 0x170 ∗
          OptPolyDecoderPBOwn block (sp + 0x170#64) .full caErr.receivingEk ∗
          ptsToU64 (sp + 0x198#64) .full msgPtr ∗
          ptsToUninit (sp + 0x1a0#64) 0x130 ∗
          SavedFrameV1 sp rb0 ∗
          V1StatePBOwn block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
    intro rb3d0 hs3 hx21_3 hsimd3
    have hrb3 : rb3d0 = { rb3d0 with sp := sp, x21 := rb.x21 } := by
      cases rb3d0; dsimp only at *; rw [hs3, hx21_3]
    conv in regsOwn _ => rw [hrb3]
    have hmerge_2d0 :
        (ptsToUninit sp 0x170 ∗ ptsToUninit (sp + 0x170#64) 40 ∗
         ptsToUninit (sp + 0x198#64) 8 ∗ ptsToUninit (sp + 0x1a0#64) 0x130) =
        ptsToUninit sp 0x2d0 := by
      have m0 := ptsToUninit_merge_step (base := sp) (m := 0x170) (n := 40) (by omega)
      have m1 := ptsToUninit_merge_step (base := sp) (m := 0x198) (n := 8) (by omega)
      have m2 := ptsToUninit_merge_step (base := sp) (m := 0x1a0) (n := 0x130) (by omega)
      rw [show (0x170 + 40 : Nat) = 0x198 from rfl] at m0
      rw [show (0x198 + 8 : Nat) = 0x1a0 from rfl] at m1
      rw [show (0x1a0 + 0x130 : Nat) = 0x2d0 from rfl] at m2
      simp only [← sepConj_assoc, m0, m1, m2]
    rcases hdec : caErr.receivingEk with _ | dec
    · dsimp only [OptPolyDecoderPBOwn]; sym_open_inv as ⟨tail⟩
      have hb_28 : (sp + 0x170#64).toNat + 40 ≤ 2 ^ 64 := ‹_›
      have htail32 : tail.length = 32 := ‹_›
      sym_steps to 0xa84; sym_bind_regs rba84
      apply Reaches.bupd_left
      · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit sp 0x170 ∗
           (ptsToU64 (sp + 0x170#64) .full vecNoneNicheWord ∗ ptsTo ((sp + 0x170#64) + 8#64) .full tail) ∗
           ptsToU64 (sp + 0x198#64) .full msgPtr ∗ ptsToUninit (sp + 0x1a0#64) 0x130) ∗ _)
        have hu1 := niche_none_to_uninit (sp + 0x170#64) vecNoneNicheWord tail 40 (by omega) hb_28
        have hu2 := u64_to_uninit (sp + 0x198#64) msgPtr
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
      have h178_eq : (sp + 0x170#64) + 8#64 = sp + 0x178#64 := by bv_omega
      have h180_eq : (sp + 0x170#64) + 16#64 = sp + 0x180#64 := by bv_omega
      have h188_eq : (sp + 0x170#64) + 0x18#64 = sp + 0x188#64 := by bv_omega
      rw [h178_eq, h180_eq]
      sym_steps to 0x3d8; sym_branch hcmn
      · exfalso; exact hne_m1 (eq_of_beq hcmn)
      · sym_steps to 0x3e4
        have hm40 : (ptsToUninit (sp + 0x170#64) 24 ∗ ptsToUninit ((sp + 0x170#64) + 0x18#64) 16) =
            ptsToUninit (sp + 0x170#64) 40 :=
          ptsToUninit_merge_step (base := sp + 0x170#64) (m := 24) (n := 16) (by omega)
        have hu_hdr := hdr24_to_uninit (sp + 0x170#64) (BitVec.ofNat 64 cap_v) ptr_v
          (BitVec.ofNat 64 (pbToProtoPolyDecoder dec).pts.length)
        rw [h178_eq, h180_eq] at hu_hdr
        have hu_t16 := polyDec_tail16_to_uninit (sp + 0x170#64)
          (pbToProtoPolyDecoder dec).ptsNeeded (pbToProtoPolyDecoder dec).polys
          (if (pbToProtoPolyDecoder dec).isComplete then 1#8 else 0#8) pad hpad7
        have hu_40 :
            ((ptsToU64 (sp + 0x170#64) .full (BitVec.ofNat 64 cap_v) ∗
              ptsToU64 (sp + 0x178#64) .full ptr_v ∗
              ptsToU64 (sp + 0x180#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder dec).pts.length)) ∗
             (ptsToU32 ((sp + 0x170#64) + 0x18#64) .full (pbToProtoPolyDecoder dec).ptsNeeded ∗
              ptsToU32 ((sp + 0x170#64) + 0x1c#64) .full (pbToProtoPolyDecoder dec).polys ∗
              ptsToU8 ((sp + 0x170#64) + 0x20#64) .full (if (pbToProtoPolyDecoder dec).isComplete then 1#8 else 0#8) ∗
              ptsTo ((sp + 0x170#64) + 0x21#64) .full pad)) ⊢ |==> ptsToUninit (sp + 0x170#64) 40 :=
          Entails.trans (bupd_sep hu_hdr hu_t16) (bupd_mono (Entails.of_eq hm40))
        have hu_msg := u64_to_uninit (sp + 0x198#64) msgPtr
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
              (ptsToUninit sp 0x170 ∗
               ((ptsToU64 (sp + 0x170#64) .full (BitVec.ofNat 64 cap_v) ∗
                 ptsToU64 (sp + 0x178#64) .full ptr_v ∗
                 ptsToU64 (sp + 0x180#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder dec).pts.length)) ∗
                (ptsToU32 ((sp + 0x170#64) + 0x18#64) .full (pbToProtoPolyDecoder dec).ptsNeeded ∗
                 ptsToU32 ((sp + 0x170#64) + 0x1c#64) .full (pbToProtoPolyDecoder dec).polys ∗
                 ptsToU8 ((sp + 0x170#64) + 0x20#64) .full (if (pbToProtoPolyDecoder dec).isComplete then 1#8 else 0#8) ∗
                 ptsTo ((sp + 0x170#64) + 0x21#64) .full pad)) ∗
               ptsToU64 (sp + 0x198#64) .full msgPtr ∗ ptsToUninit (sp + 0x1a0#64) 0x130) ∗ _)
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
          sym_steps to 0x3fc; sym_bind_regs rb3fc
          apply Reaches.bupd_left
          · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
              (ptsToUninit sp 0x170 ∗
               ((ptsToU64 (sp + 0x170#64) .full (BitVec.ofNat 64 cap_v) ∗
                 ptsToU64 (sp + 0x178#64) .full ptr_v ∗
                 ptsToU64 (sp + 0x180#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder dec).pts.length)) ∗
                (ptsToU32 ((sp + 0x170#64) + 0x18#64) .full (pbToProtoPolyDecoder dec).ptsNeeded ∗
                 ptsToU32 ((sp + 0x170#64) + 0x1c#64) .full (pbToProtoPolyDecoder dec).polys ∗
                 ptsToU8 ((sp + 0x170#64) + 0x20#64) .full (if (pbToProtoPolyDecoder dec).isComplete then 1#8 else 0#8) ∗
                 ptsTo ((sp + 0x170#64) + 0x21#64) .full pad)) ∗
               ptsToU64 (sp + 0x198#64) .full msgPtr ∗ ptsToUninit (sp + 0x1a0#64) 0x130) ∗ _)
            apply bupd_frame_right
            exact Entails.trans (bupd_frame_left _ (bupd_sep hu_40 (bupd_frame_right _ hu_msg)))
              (bupd_mono (Entails.of_eq hmerge_2d0))
          · refine Reaches.mono_pre ?_
              (v1_drop_slice_loop_3fc deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
                mErr ptr_v cap_v endLen pa sa e rb0 hmm hsp0 hsp_b hcap_ne hcap_v63 hptr_ne hb_ptrv
                hp_step hs_step hpa' hsa' (pbToProtoPolyDecoder dec).pts 0 rb3fc hpts_ne (by omega)
                rfl rfl rfl rfl (by simp [rb3fc]) (hsimd3.of_step rb3fc))
            have hz_pts : ptsToUninit ptr_v (0 * 24) = emp := Carbon.ptsToUninit_zero ptr_v
            rw [hz_pts, emp_sepConj, show ptr_v + BitVec.ofNat 64 (0 * 24) = ptr_v by simp, Nat.zero_add]
            dsimp only [rb3fc, sp]; sep_perm
  have hrb_eq : rb = { rb with sp := sp } := by cases rb; dsimp only [sp] at hrb_sp ⊢; rw [hrb_sp]
  conv in regsOwn _ => rw [hrb_eq]
  have hm170 : (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x80) = ptsToUninit sp 0x170 :=
    ptsToUninit_merge_step (base := sp) (m := 0xf0) (n := 0x80) (by omega)
  rcases huc : caErr.uc with _ | u
  · dsimp only [OptUnchunkedCt1SentPBOwn]; sym_open_inv as ⟨tail⟩
    have hb_80 : (sp + 0xf0#64).toNat + 0x80 ≤ 2 ^ 64 := ‹_›
    have htail120 : tail.length = 120 := ‹_›
    sym_steps to 0x3d0; sym_bind_regs rb3d0
    apply Reaches.bupd_left
    · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToUninit sp 0xf0 ∗
         (ptsToU64 (sp + 0xf0#64) .full vecNoneNicheWord ∗ ptsTo ((sp + 0xf0#64) + 8#64) .full tail)) ∗ _)
      exact bupd_frame_right _ (Entails.trans (bupd_frame_left _
        (niche_none_to_uninit (sp + 0xf0#64) vecNoneNicheWord tail 0x80 (by omega) hb_80))
        (bupd_mono (Entails.of_eq hm170)))
    · exact Reaches.mono_pre (by sep_perm) (h_at3d0 rb3d0 rfl rfl (hsimd.of_step rb3d0))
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
    sym_steps to 0x3c4; sym_branch hcmn
    · exfalso; exact hne_m1 (eq_of_beq hcmn)
    · sym_steps to 0x3cc
      sep_rw [hreclose_uc]
      sym_call (drop_no_refund_u_ok deps.codec (deps.drop_unchunked_cser_ok rfl (sp + 0xf0#64) u' pa sa))
      sym_bind_regs rb3d0
      refine Reaches.mono_pre ?_ (h_at3d0 rb3d0 rfl rfl (hsimd.of_sym_call rb3d0 hcs))
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 0x80) ∗ _) ?_
      rw [hm170]; sep_perm

end DropVec

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec
