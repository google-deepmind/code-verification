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
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSInner
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked

/-!
# SPQR v1.6.0 `Chunked::EkReceivedCt1Sampled` Outer Field Tag Arms (`ProtoMergeChunkedERCSTags`)

Proves outer field-tag handlers (tag 2 `sendingCt1`, tag 1 inlined `Unchunked::Ct1SentEkReceived`),
`.rodata.cst16+0x70` framing, and sub-message budget lemmas for
`V1State.Chunked.EkReceivedCt1Sampled` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSTags

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs emp ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches pers_dup sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_mono bupd_frame_r ptsTo_append ptsTo_uninit_of_full)
open Carbon.ObjLink (LinkPlacement RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey checkWireType mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep
  decodeVarint_length_lt decodeKey_length_lt mergeLoopBin mergeLoopBin_fuel mergeMessageBin
  protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
  protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecSliceOwn SpqrNestedByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn ChunkedEkReceivedCt1SampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeChunkedEkRecvCt1SampledAtom mergeMessage_suffix
  ProstSubCursorOwn prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all
  mergeMessage_of_bin_none)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame144X25 regs_with_x0
  regs_with_x0_x1 err_ptr_ne_zero reaches_forget_sub_cursor refold_sub_cursor
  join_pts_8_1_1 uninit_8_eq uninit_9_1_eq nonown_init_8 nonown_init_append)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (merge_polynomial_encoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSBase (chunkedEkRecvCt1SampledMaxVecLen
  sendingCt1_pts_polys_le chunkedERCS_vec_after_sendingCt1 q0ZeroNeg1Bytes spFrame144_bounds
  optSlice_to_uninit w0_from_x8_tr8 ercs_hcan_sc ercsPost OuterCtx InnerCtx ErcsOuterIH
  ercs_err354 ercs_err334 ercs_err328)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSInner (ercs_inner_loop)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU PolyEncFlexOwn SpqrProtoCodecDepsU
  sub_decode_varint_u_ok sub_message_merge_u_ok loopU_err_of_field)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (stackNeedU_varint_le stackNeedU_sub_le
  loopBudgetU_varint_le sub_len_bv_u UcCt1SentEkRecvFlexOwn ucCt1SentEkRecvFlexOwn_to_own
  polyEncStepCanon ucCt1SentEkRecvStepCanon chunkedERCSStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (innerBudgetU_init)
open LibsignalBinary.Generated.Spqr (cst16_off70Atom)

/-! ## 1. Outer `.rodata.cst16+0x70`, Niche, & Sub-Budget Helpers -/

theorem reaches_with_cst16_off70 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded cst16_off70Atom pl)
    (hk : (pl.atomAddr cst16_off70Atom.id).toNat % 16 = 0 →
      (pl.atomAddr cst16_off70Atom.id).toNat + 16 ≤ 2 ^ 48 →
      Reaches onExit pc (ctx ∗ ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded
        q0ZeroNeg1Bytes ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  have hb := roDataAtomLoaded_bounds cst16_off70Atom pl
  have hr := roDataAtomLoaded_noRelocs (atom := cst16_off70Atom) (pl := pl)
  rw [show cst16_off70Atom.bytes = q0ZeroNeg1Bytes by decide] at hr
  rw [show cst16_off70Atom.align.max 1 = 16 by decide, show cst16_off70Atom.size = 16 by decide] at hb
  have hro' := Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono hb hr)
  have hdup : (ctx ∗ R) ⊢ (⌜(pl.atomAddr cst16_off70Atom.id).toNat % 16 = 0 ∧
      (pl.atomAddr cst16_off70Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
      (ctx ∗ ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded q0ZeroNeg1Bytes ∗ R)) :=
    Entails.trans (sepConj_mono_left R (Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans hro hro')))) (by sep_perm)
  exact Reaches.mono_pre hdup (Reaches.pure_left fun ⟨hal, hbnd⟩ => hk hal hbnd)

theorem reaches_optPrefix_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) (uLen tLen : Nat)
    {tail : List (BitVec 8)} (htail : tail.length = tLen)
    (hu8 : 8 ≤ uLen) (hsub : uLen - 8 ≤ tLen) (h128 : uLen ≤ 128) (ht63 : tLen < 2 ^ 63)
    (hsplit : P ⊢ (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit ptr uLen ∗
      ptsTo (ptr + BitVec.ofNat 64 uLen) .full (tail.drop (uLen - 8))) ∗ R) post) :
    Reaches onExit pc P post := by
  have htk : (tail.take (uLen - 8)).length = uLen - 8 := by simp [htail]; omega
  have hdr : (tail.drop (uLen - 8)).length = tLen - (uLen - 8) := by simp [htail]
  have hsp_tail := ptsTo_append (addr := ptr + 8#64) (dq := .full)
    (bs1 := tail.take (uLen - 8)) (bs2 := tail.drop (uLen - 8)) (by rw [htk, hdr]; omega)
  have hadd : (ptr + 8#64) + BitVec.ofNat 64 (uLen - 8) = ptr + BitVec.ofNat 64 uLen := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [List.take_append_drop, htk, hadd] at hsp_tail
  have h1 : (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> (ptsToUninit ptr uLen ∗ ptsTo (ptr + BitVec.ofNat 64 uLen) .full (tail.drop (uLen - 8))) := by
    rw [hsp_tail, ← Carbon.sepConj_assoc]
    exact Entails.trans (sepConj_mono_left _ (optSlice_to_uninit ptr uLen tail hu8 (by omega) h128))
      (bupd_frame_r _ _)
  exact Reaches.bupd_left (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _))) hk

theorem reaches_optCt1SentEkReceived_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)} (htail : tail.length = 120)
    (hsplit : P ⊢ (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : Reaches onExit pc
      ((ptsToUninit ptr 80 ∗ ptsTo (ptr + 80#64) .full ((tail.drop 72).take 40) ∗
        ptsToUninit (ptr + 0x78#64) 8) ∗ R) post) :
    Reaches onExit pc P post := by
  have ht72 : (tail.take 72).length = 72 := by simp [htail]
  have ht40 : ((tail.drop 72).take 40).length = 40 := by simp [htail]
  have ht8 : (tail.drop 112).length = 8 := by simp [htail]
  have hcat : tail = tail.take 72 ++ ((tail.drop 72).take 40 ++ tail.drop 112) := by
    have h1 := (List.take_append_drop 72 tail).symm
    have h2 := (List.take_append_drop 40 (tail.drop 72)).symm
    rw [List.drop_drop] at h2; exact h1.trans (congrArg (tail.take 72 ++ ·) h2)
  have hs1 := ptsTo_append (addr := ptr + 8#64) (dq := .full)
    (bs1 := tail.take 72) (bs2 := (tail.drop 72).take 40 ++ tail.drop 112)
    (by rw [List.length_append, ht72, ht40, ht8]; decide)
  rw [← hcat, ht72, show (ptr + 8#64) + 72#64 = ptr + 80#64 by rw [BitVec.add_assoc]; rfl] at hs1
  have hs2 := ptsTo_append (addr := ptr + 80#64) (dq := .full)
    (bs1 := (tail.drop 72).take 40) (bs2 := tail.drop 112) (by rw [ht40, ht8]; decide)
  rw [ht40, show (ptr + 80#64) + 40#64 = ptr + 0x78#64 by rw [BitVec.add_assoc]; rfl] at hs2
  have hu80 := optSlice_to_uninit ptr 80 tail (by decide) (by omega) (by decide)
  have hu8 : ptsTo (ptr + 0x78#64) .full (tail.drop 112) ⊢ |==> ptsToUninit (ptr + 0x78#64) 8 := by
    simpa [ht8] using ptsTo_uninit_of_full (ptr + 0x78#64) (tail.drop 112)
  have hstep1 : P ⊢ |==> ((ptsToUninit ptr 80 ∗ ptsTo (ptr + 80#64) .full ((tail.drop 72).take 40) ∗
      ptsTo (ptr + 0x78#64) .full (tail.drop 112)) ∗ R) := by
    refine Entails.trans hsplit ?_; rw [hs1, hs2]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full (tail.take 72)) ∗
      (ptsTo (ptr + 80#64) .full ((tail.drop 72).take 40) ∗
        ptsTo (ptr + 0x78#64) .full (tail.drop 112) ∗ R)) ?_
    exact Entails.trans (sepConj_mono_left _ hu80) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))
  have hstep2 : ((ptsToUninit ptr 80 ∗ ptsTo (ptr + 80#64) .full ((tail.drop 72).take 40) ∗
      ptsTo (ptr + 0x78#64) .full (tail.drop 112)) ∗ R) ⊢
      |==> ((ptsToUninit ptr 80 ∗ ptsTo (ptr + 80#64) .full ((tail.drop 72).take 40) ∗
        ptsToUninit (ptr + 0x78#64) 8) ∗ R) := by
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ptr + 0x78#64) .full (tail.drop 112) ∗
      (ptsToUninit ptr 80 ∗ ptsTo (ptr + 80#64) .full ((tail.drop 72).take 40) ∗ R)) ?_
    exact Entails.trans (sepConj_mono_left _ hu8) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))
  exact Reaches.bupd_left hstep1 (Reaches.bupd_left hstep2 hk)

def NestedVecTail (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (vecs : List (List (BitVec 8))) (cap : Nat) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
    (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
        block bufPtr (cap * 24) else emp))

theorem nestedVec_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (vecs : List (List (BitVec 8))) :
    SpqrNestedByteVecOwn block ptr .full vecs ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ NestedVecTail block ptr vecs cap := by
  unfold SpqrNestedByteVecOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap24, hbnz, hal8, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine pure_sepConj_intro_left (by omega) (sepConj_mono_right _ ?_)
  unfold NestedVecTail; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hb24, hle, hcap24, hbnz, hal8, hbc⟩ Entails.rfl

theorem nestedVec_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (vecs : List (List (BitVec 8)))
    (cap : Nat) :
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ NestedVecTail block ptr vecs cap) ⊢
      SpqrNestedByteVecOwn block ptr .full vecs := by
  unfold NestedVecTail SpqrNestedByteVecOwn
  rw [Carbon.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  rw [Carbon.sepConj_comm]; simp only [Carbon.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap24, hbnz, hal8, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hb24, hle, hcap24, hbnz, hal8, hbc⟩ ?_; unfold ptsToU64; sep_perm

/-! ## 2. Outer Step Context & Tag 2 / Tag 1 Arms -/

section OuterTags

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.EkReceivedCt1Sampled) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

private theorem ercsOwn_of_uc (curM : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (hb184 : msgPtr.toNat + 0xb8 ≤ 2 ^ 64) :
    (UnchunkedCt1SentEkReceivedPBOwn block msgPtr .full u ∗
      OptPolyEncoderPBOwn block (msgPtr + 0x80#64) .full curM.sendingCt1) ⊢
      ChunkedEkReceivedCt1SampledPBOwn block msgPtr .full { curM with uc := some u } :=
  pure_sepConj_intro_left hb184 Entails.rfl

private theorem ercsOwn_of_ct1 (curM : V1State.Chunked.EkReceivedCt1Sampled)
    (e : PolynomialEncoder) (hb184 : msgPtr.toNat + 0xb8 ≤ 2 ^ 64) :
    (OptUnchunkedCt1SentEkReceivedPBOwn block msgPtr .full curM.uc ∗
      PolynomialEncoderPBOwn block (msgPtr + 0x80#64) .full e) ⊢
      ChunkedEkReceivedCt1SampledPBOwn block msgPtr .full { curM with sendingCt1 := some e } :=
  pure_sepConj_intro_left hb184 Entails.rfl

structure OuterStep {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (_oc : OuterCtx deps bs rest0 len rb0) (fuel : Nat)
    (curM : V1State.Chunked.EkReceivedCt1Sampled) (cur : List (BitVec 8))
    (curPhys curSlots : Nat) (rb : MachineRegs) : Prop where
  hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1
  hcur_le : cur.length ≤ rest0.length
  hvec_cur : chunkedEkRecvCt1SampledMaxVecLen curM + cur.length ≤ deps.maxVecCap
  hgt : rest0.length - len.toNat < cur.length
  hrb_sp : rb.sp = rb0.sp - 144#64
  hx19 : rb.x19 = bufPtrPtr
  hx20 : rb.x20 = msgPtr
  hx21 : rb.x21 = slicePtr
  hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)
  hx23 : rb.x23 = 1#64
  hx24 : rb.x24 = 8#64
  hcs0 : CsAboveX25 rb0 rb
  hloop_eq : mergeLoopBin V1State.Chunked.EkReceivedCt1Sampled.mergeField
      (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
    mergeLoopBin V1State.Chunked.EkReceivedCt1Sampled.mergeField
      (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98
  hb : LoopBudgetU mode V1State.Chunked.EkReceivedCt1Sampled.mergeField chunkedERCSStepCanon
    deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail
    () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots

set_option linter.unusedSectionVars false in
theorem OuterStep.withRegs {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    {oc : OuterCtx deps bs rest0 len rb0} {fuel : Nat} {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur : List (BitVec 8)} {curPhys curSlots : Nat} {rb : MachineRegs}
    (st : OuterStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail oc fuel curM cur curPhys curSlots rb)
    (rb' : MachineRegs) (hsp : rb'.sp = rb0.sp - 144#64) (h19 : rb'.x19 = bufPtrPtr)
    (h20 : rb'.x20 = msgPtr) (h21 : rb'.x21 = slicePtr)
    (h22 : rb'.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)) (h23 : rb'.x23 = 1#64)
    (h24 : rb'.x24 = 8#64) (hcs' : CsAboveX25 rb0 rb') :
    OuterStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail oc fuel curM cur curPhys curSlots rb' :=
  ⟨st.hfuel, st.hcur_le, st.hvec_cur, st.hgt, hsp, h19, h20, h21, h22, h23, h24, hcs', st.hloop_eq, st.hb⟩

set_option linter.unusedSectionVars false in
theorem OuterStep.rb_x8_eq {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    {oc : OuterCtx deps bs rest0 len rb0} {fuel : Nat} {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur : List (BitVec 8)} {curPhys curSlots : Nat} {rb : MachineRegs} {v8 : BitVec 64}
    (st : OuterStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail oc fuel curM cur curPhys curSlots rb)
    (hx8 : rb.x8 = v8) :
    rb =
      { rb with
        sp := rb0.sp - 144#64, x8 := v8, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
  rcases st with ⟨_, _, _, _, hsp, h19, h20, h21, h22, h23, h24, _, _, _⟩
  cases rb; subst hsp hx8 h19 h20 h21 h22 h23 h24; rfl

set_option linter.unusedSectionVars false in
theorem OuterStep.rb_x0_x1_eq {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    {oc : OuterCtx deps bs rest0 len rb0} {fuel : Nat} {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur : List (BitVec 8)} {curPhys curSlots : Nat} {rb : MachineRegs} {v0 v1 : BitVec 64}
    (st : OuterStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail oc fuel curM cur curPhys curSlots rb)
    (hx0 : rb.x0 = v0) (hx1 : rb.x1 = v1) :
    rb =
      { rb with
        sp := rb0.sp - 144#64, x0 := v0, x1 := v1, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
  rcases st with ⟨_, _, _, _, hsp, h19, h20, h21, h22, h23, h24, _, _, _⟩
  cases rb; subst hsp hx0 hx1 h19 h20 h21 h22 h23 h24; rfl

set_option linter.unusedSectionVars false in
theorem OuterStep.rb_x1_x8_eq {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    {oc : OuterCtx deps bs rest0 len rb0} {fuel : Nat} {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur : List (BitVec 8)} {curPhys curSlots : Nat} {rb : MachineRegs} {v1 v8 : BitVec 64}
    (st : OuterStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail oc fuel curM cur curPhys curSlots rb)
    (hx1 : rb.x1 = v1) (hx8 : rb.x8 = v8) :
    rb =
      { rb with
        sp := rb0.sp - 144#64, x1 := v1, x8 := v8, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
  rcases st with ⟨_, _, _, _, hsp, h19, h20, h21, h22, h23, h24, _, _, _⟩
  cases rb; subst hsp hx1 hx8 h19 h20 h21 h22 h23 h24; rfl

abbrev ercsOuterAt (off : BitVec 64) (rb0 rb : MachineRegs) (mid : SepProp)
    (rest : List (BitVec 8)) (curPhys curSlots : Nat) : Prop :=
  Reaches onExit (pl.atomAddr mergeChunkedEkRecvCt1SampledAtom.id + off)
    (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
      ptsTo (rb0.sp - 144#64) .full q0ZeroNeg1Bytes ∗
      ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗ SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗
      mid ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
    (ercsPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
theorem ercs_outer_tag2_at118 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel : Nat)
    (ih : ErcsOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State.Chunked.EkReceivedCt1Sampled) (cur rest : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat) (rb : MachineRegs)
    (st : OuterStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail oc fuel curM cur curPhys curSlots rb)
    (hb184 : msgPtr.toNat + 0xb8 ≤ 2 ^ 64) (henc_can : mode = .canon → curM.sendingCt1 = none)
    (hlt_dv : rest.length < cur.length)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((2#32, wt_f), rest)) (hx8 : rb.x8 = keyVal &&& 7#64) :
    ercsOuterAt deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x118#64 rb0 rb
      (OptUnchunkedCt1SentEkReceivedPBOwn block msgPtr .full curM.uc ∗
        PolyEncFlexOwn (mode == .canon) block (msgPtr + 0x80#64) (curM.sendingCt1.getD default))
      rest curPhys curSlots := by
  unfold ercsOuterAt
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hmax_lt := deps.h_maxWireLen_lt
  have hcur_le := st.hcur_le; have hvec_cur := st.hvec_cur; have hfuel := st.hfuel
  have ⟨hsp_al, _, herr_al, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv124 := veneerAt_of_all oc.hven (off := 0x124)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have herr_f : ∀ ec, mergeMessage PolynomialEncoder.mergeField wt_f (curM.sendingCt1.getD default) rest 98 = .error ec →
      V1State.Chunked.EkReceivedCt1Sampled.mergeField curM 2#32 wt_f rest 98 = .error ec := fun ec h => by
    simp only [V1State.Chunked.EkReceivedCt1Sampled.mergeField, show (2#32 == 1#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_err h, Bind.bind, Except.bind]
  have hok_f : ∀ e' rest', mergeMessage PolynomialEncoder.mergeField wt_f (curM.sendingCt1.getD default) rest 98 = .ok (e', rest') →
      V1State.Chunked.EkReceivedCt1Sampled.mergeField curM 2#32 wt_f rest 98 = .ok ({ curM with sendingCt1 := some e' }, rest') := fun e' rest' h => by
    simp only [V1State.Chunked.EkReceivedCt1Sampled.mergeField, show (2#32 == 1#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok h, Bind.bind, Except.bind]
  have ⟨hp_pe, hs_pe, hpe_can, hcan_eq⟩ := sub_msg_need_le_u
    (subSc := polyEncStepCanon) (subF0 := ()) (nextF := ()) (by decide : 1 ≤ 3)
    st.hgt hlt_dv hdk herr_f (fun e' r' h => ⟨_, hok_f e' r' h⟩)
    (fun hcan f' p s hsc => by
      have hnone := henc_can hcan
      simp only [chunkedERCSStepCanon, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, Bool.false_and, ↓reduceIte,
        beq_self_eq_true, hnone, Option.isNone_none, Bool.and_self] at hsc
      rw [hnone]; dsimp only [Option.getD]
      rcases hmc : mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt_f () default rest 98 with _ | ⟨rf, p0, s0⟩
      · simp [hmc] at hsc
      · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩) st.hb
  have ⟨hpts_le, hpolys_le⟩ := sendingCt1_pts_polys_le curM
  have hpts_max : (curM.sendingCt1.getD default).pts.length + rest.length ≤ deps.maxVecCap := by omega
  have hpolys_max : (curM.sendingCt1.getD default).polys.length + rest.length ≤ deps.maxVecCap := by omega
  have hneed_pe : deps.stackNeedU 0 5424 ≤ deps.stackNeedU 2 5600 - 144 :=
    stackNeedU_sub_le deps 0 2 5424 5600 144 (by decide) (by decide) (by decide)
  have htr_wt := w0_from_x8_tr8 hwt_tr8
  have htr_wt2 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (keyVal &&& 7#64))) =
      BitVec.truncate 8 wt_f.toU32 := by rw [hwt_tr8]; bv_omega
  have hlen_lt62 : rest.length < 2 ^ 62 := by omega
  conv in regsOwn _ => rw [st.rb_x8_eq deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail hx8]
  sym_steps to 0x124
  generalize he0 : curM.sendingCt1.getD default = e0 at hp_pe hs_pe hpe_can hcan_eq hpts_max hpolys_max ⊢
  sym_call (sub_message_merge_u_ok (merge_polynomial_encoder_unified_atom_ok deps (msgPtr + 0x80#64) bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq e0 rest
    curPhys curSlots wt_f (by omega) hpts_max hpolys_max oc.hgrow_min hpe_can oc.hcode_pe oc.hven_pe))
  rcases hme0 : mergeMessage PolynomialEncoder.mergeField wt_f e0 rest 98 with ee | ⟨e', rest'⟩ <;>
    (have hme := he0 ▸ hme0; dsimp only)
  · sym_open_inv as ⟨eErr, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 1 ≤ 2)]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
      protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField oc.hdv0 oc.hlen_le st.hgt hdk (herr_f ee hme) st.hloop_eq st.hb
    subst hlin
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hpa_sub hsa_sub
    rw [hme0] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
    sym_branch hcbnz
    · sym_steps to 0x354; sym_bind_regs rb354
      refine Reaches.mono_pre ?_ (ercs_err354 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited { curM with sendingCt1 := some eErr } rb_ret.x0 pa' sa' e rb0 rb354
        hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (st.hcs0.of_sym_call rb354 hcs) (by omega) (by omega) (by omega) (by omega))
      unfold ptsToU64; sep_rw [ercsOwn_of_ct1 (block := block) msgPtr curM eErr hb184]; sep_perm
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_e, _⟩ := mergeMessage_suffix hme0
    have hvec_step := chunkedERCS_vec_after_sendingCt1 hme
    have ⟨hloop', hb'⟩ := sub_msg_ok_loopU protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField
      st.hgt hlt_dv hdk hme (hok_f e' rest' hme) (he0 ▸ hcan_eq) (he0 ▸ hpa_sub) (he0 ▸ hsa_sub) st.hloop_eq st.hb
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0xb0; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih { curM with sendingCt1 := some e' } rest' pa' sa' rbNext
      (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_sym_call rbNext hcs) hloop' hb')
    sep_rw [ercsOwn_of_ct1 (block := block) msgPtr curM e' hb184]; sep_perm

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
theorem ercs_outer_tag1_at15c {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel : Nat)
    (ih : ErcsOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State.Chunked.EkReceivedCt1Sampled) (cur rest : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (inF0 : Bool × Bool × Bool) (curPhys curSlots : Nat) (rb : MachineRegs)
    (st : OuterStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail oc fuel curM cur curPhys curSlots rb)
    (hb184 : msgPtr.toNat + 0xb8 ≤ 2 ^ 64)
    (huc_can : mode = .canon → curM.uc = none ∧ inF0 = (true, true, true))
    (hlt_dv : rest.length < cur.length)
    (hwt2 : ((keyVal &&& 7#64) == 2#64) = true ↔ wt_f = .lengthDelimited)
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest)) (hx8 : rb.x8 = keyVal &&& 7#64) :
    ercsOuterAt deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x15c#64 rb0 rb
      (UcCt1SentEkRecvFlexOwn inF0 block msgPtr (curM.uc.getD default) ∗
        OptPolyEncoderPBOwn block (msgPtr + 0x80#64) .full curM.sendingCt1)
      rest curPhys curSlots := by
  unfold ercsOuterAt
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hmax_lt := deps.h_maxWireLen_lt
  have hcur_le := st.hcur_le
  have ⟨hsp_al, _, _, _, _, herr10⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv168 := veneerAt_of_all oc.hven (off := 0x168); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  conv in regsOwn _ => rw [st.rb_x8_eq deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail hx8]
  sym_steps to 0x160; sym_branch hwt_ne2
  · have hwt_ne : wt_f ≠ .lengthDelimited := fun heq => (by simpa using hwt_ne2 : keyVal &&& 7#64 ≠ 2#64) (beq_iff_eq.mp (hwt2.mpr heq))
    have hmm_in : mergeMessage V1State.Unchunked.Ct1SentEkReceived.mergeField wt_f (curM.uc.getD default) rest 98 =
        .error (.unexpectedWireType .lengthDelimited wt_f) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    have hmf : V1State.Chunked.EkReceivedCt1Sampled.mergeField curM 1#32 wt_f rest 98 = .error (.unexpectedWireType .lengthDelimited wt_f) := by
      simp only [V1State.Chunked.EkReceivedCt1Sampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_in, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
      protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField oc.hdv0 oc.hlen_le st.hgt hdk hmf st.hloop_eq st.hb
    subst hlin
    sym_steps to 0x328
    sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64 ((keyVal &&& 7#64).truncate 8) 2#8 herr10),
      Entails.of_eq (uninit_9_1_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64 ((keyVal &&& 7#64).truncate 8) 2#8)]
    sym_bind_regs rb328
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
      (ercs_err328 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
        { curM with uc := some (curM.uc.getD default) } (leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 2#8])
        curPhys curSlots e rb0 rb328 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (st.hcs0.of_step rb328)
        (nonown_init_append 0x8000000000000006#64 [(keyVal &&& 7#64).truncate 8, 2#8] 6 (by simp))
        (by omega) (by omega) (by omega) (by omega)))
    sep_rw [ucCt1SentEkRecvFlexOwn_to_own inF0 block msgPtr (curM.uc.getD default),
      ercsOwn_of_uc (block := block) msgPtr curM (curM.uc.getD default) hb184]; sep_perm
  · have hwt_eq : wt_f = .lengthDelimited := hwt2.mp (beq_iff_eq.mpr (by simpa using hwt_ne2))
    subst hwt_eq; sym_steps to 0x168
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps st.hgt st.hb
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 :=
      stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint rest with edv | ⟨v, r⟩
        · exfalso
          have hmm_c : mergeMessage V1State.Unchunked.Ct1SentEkReceived.mergeField .lengthDelimited (curM.uc.getD default) rest 98 = .error edv := by
            simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv_c]
          have hmf_c : V1State.Chunked.EkReceivedCt1Sampled.mergeField curM 1#32 .lengthDelimited rest 98 = .error edv := by
            simp only [V1State.Chunked.EkReceivedCt1Sampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_c, Bind.bind, Except.bind]
          exact nomatch (loopU_err_of_field protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField
            oc.hdv0 oc.hlen_le st.hgt hdk hmf_c st.hloop_eq st.hb).1
        · exact Or.inr ⟨v, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) hdv_ok)
    rcases hdv_in : decodeVarint rest with edv | ⟨innerLen, innerRest0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_in, hpa_sub, hsa_sub⟩
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 2)]
      have hmm_in : mergeMessage V1State.Unchunked.Ct1SentEkReceived.mergeField .lengthDelimited (curM.uc.getD default) rest 98 = .error edv := by
        simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv_in]
      have hmf : V1State.Chunked.EkReceivedCt1Sampled.mergeField curM 1#32 .lengthDelimited rest 98 = .error edv := by
        simp only [V1State.Chunked.EkReceivedCt1Sampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_in, Bind.bind, Except.bind]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
        protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField oc.hdv0 oc.hlen_le st.hgt hdk hmf st.hloop_eq st.hb
      subst hlin
      conv in regsOwn _ => rw [regs_with_x0 hx0_in]
      sym_steps to 0x170; sym_branch hcbnz
      · sym_bind_regs rb334
        refine Reaches.mono_pre ?_ (ercs_err334 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with uc := some (curM.uc.getD default) } pa' sa' e rb0 rb334
          hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (st.hcs0.of_sym_call rb334 hcs) (by omega) (by omega) (by omega) (by omega))
        dsimp only [rb334]
        sep_rw [ucCt1SentEkRecvFlexOwn_to_own inF0 block msgPtr (curM.uc.getD default),
          ercsOwn_of_uc (block := block) msgPtr curM (curM.uc.getD default) hb184]; sep_perm
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_in, hx1_in⟩; have hlt_dvin := decodeVarint_length_lt hdv_in
      have hir_lt64 : innerRest0.length < 2 ^ 64 := by omega
      sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨hir_le, h1b, hir_sub, h2a, h2b, h2c⟩
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_in hx1_in]
      sym_steps to 0x19c
      sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs innerRest0 ⟨hir_le, h1b, hir_sub⟩ ⟨h2a, h2b, h2c⟩]
      sym_branch hlo_in
      · simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hir_lt64] at hlo_in
        have hlt_len_in : innerRest0.length < innerLen.toNat := by omega
        obtain ⟨ef, hmm_in⟩ := mergeMessage_of_bin_none protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
          (show mergeMessageBin V1State.Unchunked.Ct1SentEkReceived.mergeField .lengthDelimited
              (curM.uc.getD default) rest 97 = none by unfold mergeMessageBin; simp [hdv_in, Except.toOption, hlt_len_in])
        have hmf : V1State.Chunked.EkReceivedCt1Sampled.mergeField curM 1#32 .lengthDelimited rest 98 = .error ef := by
          simp only [V1State.Chunked.EkReceivedCt1Sampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_in, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
          protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField oc.hdv0 oc.hlen_le st.hgt hdk hmf st.hloop_eq st.hb
        subst hlin
        sym_steps to 0x328
        sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000007#64)]; sym_bind_regs rb328
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
          (ercs_err328 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            { curM with uc := some (curM.uc.getD default) } (leBytes64 0x8000000000000007#64)
            curPhys curSlots e rb0 rb328 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (st.hcs0.of_sym_call rb328 hcs)
            (nonown_init_8 0x8000000000000007#64 7) (by omega) (by omega) (by omega) (by omega)))
        sep_rw [ucCt1SentEkRecvFlexOwn_to_own inF0 block msgPtr (curM.uc.getD default),
          ercsOwn_of_uc (block := block) msgPtr curM (curM.uc.getD default) hb184]; sep_perm
      · simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hir_lt64] at hlo_in
        have hlen_in : innerLen.toNat ≤ innerRest0.length := by omega
        let ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots :=
          ⟨hb184, st.hcur_le, st.hvec_cur, st.hgt, hdk, hdv_in, hir_sub, hir_le, hlen_in, huc_can, st.hloop_eq, st.hb⟩
        have hb_in0 := innerBudgetU_init
          (inMf := V1State.Unchunked.Ct1SentEkReceived.mergeField) (inSc := ucCt1SentEkRecvStepCanon)
          (inF0 := inF0) (inM0 := curM.uc.getD default)
          st.hgt hdk hdv_in hlen_in (ercs_hcan_sc huc_can) st.hb
        sym_bind_regs rb1a0
        exact Reaches.mono_pre (by sep_perm)
          (ercs_inner_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih ic st.hfuel
            (innerRest0.length - (innerRest0.length - innerLen.toNat)) inF0
            (curM.uc.getD default) innerRest0 curPhys curSlots rb1a0
            (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl
            (sub_len_bv_u hir_lt64 hlen_in) (st.hcs0.of_sym_call rb1a0 hcs) rfl hb_in0)

end OuterTags

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSTags
