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
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Chunked::NoHeaderReceived` Merge Base Helpers & Error Exits (`ProtoMergeChunkedNHRBase`)

Pure nested-loop budget & vector-length lemmas, niche framing helpers, loop context bundles, and
shared error-exit blocks for `V1State.Chunked.NoHeaderReceived` `prost::encoding::message::merge`
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedNHRBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono_left sepConj_mono_right bupd_mono bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_remerge_eq length_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey skipField mergeMessage mergeOptMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin mergeMessageBin
  protoPrefixStep_unchunked_noHeaderReceived_mergeField
  protoPrefixStep_chunked_noHeaderReceived_mergeField)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn
  OptPolyDecoderPBOwn UnchunkedNoHeaderReceivedPBOwn ChunkedNoHeaderReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeAuthenticatorAtom mergePolyDecoderAtom
  mergeChunkedNoHeaderReceivedAtom ProstSubCursorOwn
  prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all
  mergeMessage_of_bin_some)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX26 SavedFrame128X26 spFrame_align16
  mergeMessageBin_of_loop)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (mergeMessage_count_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs polyDec_mergeMessage_pts_le)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec
  SpqrProtoCodecDepsU err_from_uninit_u_ok err_push_wrap_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (ucNoHeaderRecvStepCanon chunkedNHRStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (InnerBudgetU)
open LibsignalBinary.Generated.Spqr (cst8_off48Atom)

@[expose] def chunkedNoHeaderReceivedCallOffs : List Nat :=
  [0x34, 0x7c, 0xb8, 0x118, 0x148, 0x168, 0x18c, 0x1a8, 0x1fc, 0x210, 0x2b0, 0x2d8, 0x34c, 0x398]

@[expose] def chunkedNoHeaderReceivedMaxVecLen (m : V1State.Chunked.NoHeaderReceived) : Nat :=
  match m.receivingHdr with
  | none => 0
  | some d => d.pts.length

/-! ## 1. Vector-Capacity Preservation, Niche Framing, & Nested-Budget Helpers -/

theorem nhr_getD_pts_le (m : V1State.Chunked.NoHeaderReceived) :
    (m.receivingHdr.getD default).pts.length ≤ chunkedNoHeaderReceivedMaxVecLen m := by
  unfold chunkedNoHeaderReceivedMaxVecLen; cases m.receivingHdr <;> exact Nat.le_refl _

private theorem chunkedNHR_mergeField_vec_step (m : V1State.Chunked.NoHeaderReceived)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) (d : Nat)
    (m' : V1State.Chunked.NoHeaderReceived) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.NoHeaderReceived.mergeField m tag wt rest d = .ok (m', rest')) :
    chunkedNoHeaderReceivedMaxVecLen m' + rest'.length ≤
      chunkedNoHeaderReceivedMaxVecLen m + rest.length + 1 := by
  have hle := (protoPrefixStep_chunked_noHeaderReceived_mergeField m tag wt d).length_le hok
  unfold V1State.Chunked.NoHeaderReceived.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.NoHeaderReceived.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; dsimp only [chunkedNoHeaderReceivedMaxVecLen]; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte, mergeOptMessage] at hok
      rcases hm : mergeMessage PolynomialDecoder.mergeField wt (m.receivingHdr.getD default) rest d with _ | ⟨d', rest''⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩
      have hpts := polyDec_mergeMessage_pts_le hm; have hgd := nhr_getD_pts_le m
      change d'.pts.length + rest''.length ≤ chunkedNoHeaderReceivedMaxVecLen m + rest.length + 1
      omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; omega

theorem chunkedNHR_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.NoHeaderReceived}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt m bs d = .ok (m', rest')) :
    chunkedNoHeaderReceivedMaxVecLen m' + rest'.length ≤
      chunkedNoHeaderReceivedMaxVecLen m + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_noHeaderReceived_mergeField
    chunkedNHR_mergeField_vec_step hok

theorem cap_add_two_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 2#64 ≠ 0#64 := by
  intro heq; have h := congrArg BitVec.toNat heq
  have h2 : (2#64 : BitVec 64).toNat = 2 := rfl; have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h2, h0, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem forget_sp_bytes (p w : BitVec 64) :
    (ptsTo p .full (leBytes64 w) ∗ ptsToUninit (p + 8#64) 40) ⊢ |==> ptsToUninit p 48 := by
  have h1 : ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 := by
    simpa [length_leBytes64] using ptsTo_uninit_of_full p (leBytes64 w)
  rw [← ptsToUninit_remerge_eq (by decide : 48 ≤ 2 ^ 64) rfl (by decide : 8 + 40 = 48)]
  exact Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _)

theorem reaches_forget_sp_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p w : BitVec 64)
    (hsplit : P ⊢ (ptsTo p .full (leBytes64 w) ∗ ptsToUninit (p + 8#64) 40) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hsplit
    (Entails.trans (sepConj_mono_left _ (forget_sp_bytes p w)) (bupd_frame_r _ _))) hk

private theorem optAuth_none_to_uninit (ptr : BitVec 64) (tail : List (BitVec 8)) (htail : tail.length = 40) :
    (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗ ptsToUninit (ptr + 32#64) 16) := by
  have hjoin := (ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail)
    (by rw [length_leBytes64, htail]; decide)).symm
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 (leBytes64 vecNoneNicheWord).length := by rw [length_leBytes64]
  have hlen : (leBytes64 vecNoneNicheWord ++ tail).length = 48 := by rw [List.length_append, length_leBytes64, htail]
  rw [ptsToUninit_remerge_eq (base := ptr + 16#64) (addr2 := ptr + 32#64) (m := 16) (n := 16) (outCap := 32)
        (by decide) (by rw [BitVec.add_assoc]; rfl) (by decide),
      ptsToUninit_remerge_eq (base := ptr) (addr2 := ptr + 16#64) (m := 16) (n := 32) (outCap := 48)
        (by decide) rfl (by decide)]
  rw [h8, hjoin, ← hlen]; exact ptsTo_uninit_of_full ptr _

theorem reaches_optAuth_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)} (htail : tail.length = 40)
    (hsplit : P ⊢ (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗ ptsToUninit (ptr + 32#64) 16) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hsplit
    (Entails.trans (sepConj_mono_left _ (optAuth_none_to_uninit ptr tail htail)) (bupd_frame_r _ _))) hk

theorem split_uc_none_tail (ptr : BitVec 64) (tail : List (BitVec 8)) (htail : tail.length = 48) :
    ptsTo (ptr + 8#64) .full tail ⊢
      ptsTo (ptr + 8#64) .full (tail.take 40) ∗ ptsTo (ptr + 0x30#64) .full (tail.drop 40) := by
  have htake : (tail.take 40).length = 40 := by simp [htail]
  have hdrop : (tail.drop 40).length = 8 := by simp [htail]
  have hsplit := ptsTo_append (addr := ptr + 8#64) (dq := .full)
    (bs1 := tail.take 40) (bs2 := tail.drop 40) (by rw [htake, hdrop]; decide)
  rw [List.take_append_drop, htake, show (ptr + 8#64) + 40#64 = ptr + 0x30#64 by rw [BitVec.add_assoc]; rfl] at hsplit
  exact Entails.of_eq hsplit

theorem uc_some_none_intro (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (epoch : BitVec 64) (tail40 : List (BitVec 8)) (hb : ptr.toNat + 0x38 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail40 ∗
      ptsTo (ptr + 0x30#64) .full (leBytes64 epoch)) ⊢
      UnchunkedNoHeaderReceivedPBOwn block ptr .full { epoch := epoch, auth := none } := by
  unfold UnchunkedNoHeaderReceivedPBOwn OptProtoAuthenticatorOwn ptsToU64; dsimp only
  refine pure_sepConj_intro_left hb ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail40) ∗
    ptsTo (ptr + 0x30#64) .full (leBytes64 epoch)) (sepConj_mono_left _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ tail40)
  exact pure_sepConj_intro_left ⟨by omega, ht40⟩ Entails.rfl

@[expose] def ProtoAuthTail (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (a : ProtoAuthenticator) (cap : Nat) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ ptr.toNat + 24 ≤ 2 ^ 64 ∧ a.rootKey.length ≤ cap ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
    (if cap = 0 then emp else ptsTo bufPtr .full a.rootKey ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 a.rootKey.length) (cap - a.rootKey.length) ∗ block bufPtr cap else emp)) ∗
    SpqrByteVecOwn block (ptr + 24#64) .full a.macKey

theorem protoAuth_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (a : ProtoAuthenticator) :
    ProtoAuthenticatorOwn block ptr .full a ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ProtoAuthTail block ptr a cap := by
  unfold ProtoAuthenticatorOwn
  apply pure_sepConj_elim_left; intro hb48
  conv in SpqrByteVecOwn block ptr .full a.rootKey => unfold SpqrByteVecOwn
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [Carbon.sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap, hbnz, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine pure_sepConj_intro_left hcap ?_
  rw [Carbon.sepConj_assoc]; refine sepConj_mono_right _ ?_
  unfold ProtoAuthTail; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hb48, hb24, hle, hbnz, hbc⟩ (by sep_perm)

theorem protoAuth_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (a : ProtoAuthenticator)
    (cap : Nat) (hcap : cap < 2 ^ 63) :
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ProtoAuthTail block ptr a cap) ⊢
      ProtoAuthenticatorOwn block ptr .full a := by
  unfold ProtoAuthTail ProtoAuthenticatorOwn
  rw [Carbon.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  rw [Carbon.sepConj_comm]; simp only [Carbon.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb48, hb24, hle, hbnz, hbc⟩
  refine pure_sepConj_intro_left hb48 ?_
  conv in SpqrByteVecOwn block ptr .full a.rootKey => unfold SpqrByteVecOwn
  rw [Carbon.sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ cap)
  rw [Carbon.sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [Carbon.sepConj_assoc]
  refine pure_sepConj_intro_left ⟨hb24, hle, hcap, hbnz, hbc⟩ ?_
  unfold ptsToU64; sep_perm

theorem nhrOwn_of_some_uc (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (curM : V1State.Chunked.NoHeaderReceived) (u : V1State.Unchunked.NoHeaderReceived)
    (hb : ptr.toNat + 0x60 ≤ 2 ^ 64) :
    (OptPolyDecoderPBOwn block ptr .full curM.receivingHdr ∗
      UnchunkedNoHeaderReceivedPBOwn block (ptr + 0x28#64) .full u) ⊢
      ChunkedNoHeaderReceivedPBOwn block ptr .full { curM with uc := some u } :=
  pure_sepConj_intro_left hb Entails.rfl

theorem w0_from_x8_tr8 {keyVal : BitVec 64} {wt : WireType}
    (h : wt.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (keyVal &&& 7#64))))) =
      BitVec.truncate 8 wt.toU32 := by
  have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (keyVal &&& 7#64)) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 (keyVal &&& 7#64)) := BitVec.zero_or
  rw [h0, h]; bv_omega

theorem inner_exit_ok_field {bs rest innerRest0 cur_in : List (BitVec 8)} {innerLen : BitVec 64}
    {curM : V1State.Chunked.NoHeaderReceived} {curU : V1State.Unchunked.NoHeaderReceived}
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hir_sub : innerRest0 = bs.drop (bs.length - innerRest0.length)) (hir_le : innerRest0.length ≤ bs.length)
    (hcur_sub : cur_in = bs.drop (bs.length - cur_in.length))
    (hlen_in : innerLen.toNat ≤ innerRest0.length) (heq_in : cur_in.length = innerRest0.length - innerLen.toNat)
    (hloop_in : mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97) :
    V1State.Chunked.NoHeaderReceived.mergeField curM 1#32 .lengthDelimited rest 98 =
      .ok ({ curM with uc := some curU }, cur_in) := by
  have hsome_cur : mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
      (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in
      (innerRest0.length - innerLen.toNat) 97 = some curU := by rw [mergeLoopBin.eq_def]; simp [heq_in]
  have hsome_bin : mergeMessageBin V1State.Unchunked.NoHeaderReceived.mergeField .lengthDelimited
      (curM.uc.getD default) rest 97 = some (curU, innerRest0.drop innerLen.toNat) := by
    rw [mergeMessageBin_of_loop hdv_in hlen_in, hloop_in, hsome_cur]; rfl
  have hmm_in := mergeMessage_of_bin_some protoPrefixStep_unchunked_noHeaderReceived_mergeField hsome_bin
  have hdrop_eq : innerRest0.drop innerLen.toNat = cur_in := by rw [hir_sub, List.drop_drop, hcur_sub]; congr 1; omega
  rw [hdrop_eq] at hmm_in
  simp only [V1State.Chunked.NoHeaderReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_ok hmm_in, Bind.bind, Except.bind]

theorem nhr_hout_err (curM : V1State.Chunked.NoHeaderReceived) (rest : List (BitVec 8)) (ef : DecodeErr)
    (he : mergeMessage V1State.Unchunked.NoHeaderReceived.mergeField .lengthDelimited (curM.uc.getD default) rest 98 = .error ef) :
    V1State.Chunked.NoHeaderReceived.mergeField curM 1#32 .lengthDelimited rest 98 = .error ef := by
  simp only [V1State.Chunked.NoHeaderReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err he, Bind.bind, Except.bind]

theorem nhr_hout_split (curM : V1State.Chunked.NoHeaderReceived) (rest : List (BitVec 8)) (nextM : V1State.Chunked.NoHeaderReceived) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.NoHeaderReceived.mergeField curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest')) :
    ∃ uFin, mergeMessage V1State.Unchunked.NoHeaderReceived.mergeField .lengthDelimited (curM.uc.getD default) rest 98 = .ok (uFin, rest') := by
  simp only [V1State.Chunked.NoHeaderReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage, Bind.bind, Except.bind] at hok
  rcases hm : mergeMessage V1State.Unchunked.NoHeaderReceived.mergeField .lengthDelimited (curM.uc.getD default) rest 98 with _ | ⟨uFin, r''⟩
  · simp [hm] at hok
  · rw [hm] at hok; simp only [Except.ok.injEq, Prod.mk.injEq] at hok
    exact ⟨uFin, by rw [hok.2]⟩

theorem nhr_hcan_sc {mode : BudgetMode} {curM : V1State.Chunked.NoHeaderReceived} {rest : List (BitVec 8)}
    (huc_can : mode = .canon → curM.uc = none) :
    mode = .canon → ∀ f' p s, chunkedNHRStepCanon () curM 1#32 .lengthDelimited rest = some (f', p, s) →
      f' = () ∧ ∃ rf, mergeMsgCanon V1State.Unchunked.NoHeaderReceived.mergeField ucNoHeaderRecvStepCanon
        .lengthDelimited () (curM.uc.getD default) rest 98 = some (rf, p, s) := by
  intro hcan f' p s hsc
  have hnone := huc_can hcan
  simp only [chunkedNHRStepCanon, beq_self_eq_true, hnone, Option.isNone_none, Bool.and_self, ↓reduceIte] at hsc
  rw [hnone]; dsimp only [Option.getD]
  rcases hmc : mergeMsgCanon V1State.Unchunked.NoHeaderReceived.mergeField ucNoHeaderRecvStepCanon
      .lengthDelimited () default rest 98 with _ | ⟨rf, p0, s0⟩
  · simp [hmc] at hsc
  · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩

/-! ## 2. Context Bundles, Loop Invariant Abbreviations, & Shared Error Exits -/

section BaseExits

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.NoHeaderReceived) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

abbrev nhrPost (wt : WireType) (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (deps.stackNeedU 2 5600) ∗
    (prostMessageMergeUnifiedSpec ChunkedNoHeaderReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
      V1State.Chunked.NoHeaderReceived.mergeField
      heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99)
      (msgSlotsNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99)
      (deps.stackNeedU 2 5600)).post rb0 rb'

structure OuterCtx (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) : Prop where
  hcode : ctx ⊢ CodeAtomLoaded mergeChunkedNoHeaderReceivedAtom pl
  hcode_pd : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl
  hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl
  h_ro : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl
  hven : AtomNoVeneers pl mergeChunkedNoHeaderReceivedAtom.id chunkedNoHeaderReceivedCallOffs
  hven_pd : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs
  hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs
  hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots
  hsp0 : rb0.sp.toNat % 16 = 0
  hsp_bound : 128 ≤ rb0.sp.toNat
  hbs_max : bs.length ≤ deps.maxWireLen
  hdv0 : decodeVarint bs = .ok (len, rest0)
  hr0_sub : rest0 = bs.drop (bs.length - rest0.length)
  hr0_le : rest0.length ≤ bs.length
  hlen_le : len.toNat ≤ rest0.length

structure InnerCtx {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (_oc : OuterCtx deps bs rest0 len rb0)
    (curM : V1State.Chunked.NoHeaderReceived) (cur rest innerRest0 : List (BitVec 8))
    (innerLen : BitVec 64) (curPhys curSlots : Nat) : Prop where
  hb96 : msgPtr.toNat + 0x60 ≤ 2 ^ 64
  hcur_le : cur.length ≤ rest0.length
  hvec_cur : chunkedNoHeaderReceivedMaxVecLen curM + cur.length ≤ deps.maxVecCap
  hgt_out : rest0.length - len.toNat < cur.length
  hdk_out : decodeKey cur = .ok ((1#32, .lengthDelimited), rest)
  hdv_in : decodeVarint rest = .ok (innerLen, innerRest0)
  hir_sub : innerRest0 = bs.drop (bs.length - innerRest0.length)
  hir_le : innerRest0.length ≤ bs.length
  hlen_in : innerLen.toNat ≤ innerRest0.length
  huc_can : mode = .canon → curM.uc = none
  hloop_out : mergeLoopBin V1State.Chunked.NoHeaderReceived.mergeField
      (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
    mergeLoopBin V1State.Chunked.NoHeaderReceived.mergeField
      (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98
  hb : LoopBudgetU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon
    deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail
    () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots

abbrev NhrOuterIH (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  ∀ (curM : V1State.Chunked.NoHeaderReceived) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (rb : MachineRegs),
    cur.length - (rest0.length - len.toNat) ≤ fuel → cur.length ≤ rest0.length →
    chunkedNoHeaderReceivedMaxVecLen curM + cur.length ≤ deps.maxVecCap →
    rb.sp = rb0.sp - 128#64 → rb.x19 = bufPtrPtr → rb.x20 = msgPtr → rb.x21 = slicePtr →
    rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat) → rb.x23 = vecNoneNicheWord →
    rb.x24 = 1#64 → rb.x25 = 8#64 → CsAboveX26 rb0 rb →
    mergeLoopBin V1State.Chunked.NoHeaderReceived.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
      mergeLoopBin V1State.Chunked.NoHeaderReceived.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98 →
    LoopBudgetU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon
      deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail
      () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots →
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0xa8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗
        ChunkedNoHeaderReceivedPBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)

abbrev NhrInnerIH (rest0 : List (BitVec 8)) (len : BitVec 64) (curM : V1State.Chunked.NoHeaderReceived)
    (innerRest0 : List (BitVec 8)) (innerLen : BitVec 64) (curPhys curSlots : Nat) (rb0 : MachineRegs) (fuel_in : Nat) : Prop :=
  ∀ (curU : V1State.Unchunked.NoHeaderReceived) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat) (rb : MachineRegs),
    cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in → cur_in.length ≤ innerRest0.length →
    rb.sp = rb0.sp - 128#64 → rb.x19 = bufPtrPtr → rb.x20 = msgPtr → rb.x21 = slicePtr →
    rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat) → rb.x23 = vecNoneNicheWord →
    rb.x24 = 1#64 → rb.x25 = 8#64 → rb.x26 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) →
    CsAboveX26 rb0 rb →
    mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97 →
    InnerBudgetU mode V1State.Unchunked.NoHeaderReceived.mergeField ucNoHeaderRecvStepCanon
      deps.stepPhys deps.stepSlots curPhys curSlots () (curM.uc.getD default) innerRest0
      (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in →
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0x198#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗
        OptPolyDecoderPBOwn block msgPtr .full curM.receivingHdr ∗
        UnchunkedNoHeaderReceivedPBOwn block (msgPtr + 0x28#64) .full curU ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)

set_option linter.unusedSectionVars false in
theorem nhr_err80 (_hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.NoHeaderReceived) (pa' sa' : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedNoHeaderReceivedAtom pl)
    (hmm : mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 128 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hcs0 : CsAboveX26 rb0 rb)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa')
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa') :
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0x80#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗
        ChunkedNoHeaderReceivedPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x0 3 ∗ heap pa' sa')
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 hsp0 hsp_bound
  unfold nhrPost prostMessageMergeUnifiedSpec; rw [hmm]
  rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  dsimp only [SavedFrame128X26]; sym_steps; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ mErr))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
  have hp := And.intro hpa' hsa'; sep_frame

set_option linter.unusedSectionVars false in
theorem nhr_err78 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.NoHeaderReceived) (initBytes : List (BitVec 8))
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedNoHeaderReceivedAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedNoHeaderReceivedAtom.id chunkedNoHeaderReceivedCallOffs)
    (hmm : mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 128 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hcs0 : CsAboveX26 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0x78#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsTo (rb0.sp - 128#64) .full initBytes ∗
        ptsToUninit ((rb0.sp - 128#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗ ChunkedNoHeaderReceivedPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv7c := veneerAt_of_all hven (off := 0x7c); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, hsp48, _, _⟩ := spFrame_align16 128 hsp0 hsp_bound; obtain ⟨hl48, hl8, hkind⟩ := hinit
  have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 128 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x7c
  sym_call (err_from_uninit_u_ok deps rfl (rb0.sp - 128#64) initBytes 3 pa sa); sym_bind_regs rb80
  exact Reaches.mono_pre (by sep_perm) (nhr_err80 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
    physAvail slotsAvail rfl wt mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rb80
    hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb80 hcs) hpa' hsa')

set_option linter.unusedSectionVars false in
theorem nhr_err2b8 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.NoHeaderReceived) (pa sa : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedNoHeaderReceivedAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedNoHeaderReceivedAtom.id chunkedNoHeaderReceivedCallOffs)
    (hmm : mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 128 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hcs0 : CsAboveX26 rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0x2b8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗
        ChunkedNoHeaderReceivedPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x1 2 ∗ heap pa sa)
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv2d8 := veneerAt_of_all hven (off := 0x2d8); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 hsp0 hsp_bound
  have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 128 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x2d8; sym_bind_regs rbPush
  let entry : ProstStackEntry := ⟨rbPush.x1, rbPush.x2, rbPush.x3, rbPush.x4⟩
  have hpure_push : rbPush.x0 = rb0.sp - 128#64 ∧ rbPush.x1 = entry.msgPtr ∧ rbPush.x2 = entry.msgLen ∧
      rbPush.x3 = entry.fieldPtr ∧ rbPush.x4 = entry.fieldLen ∧ (2 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_step, hs_step⟩
  sym_call (err_push_wrap_u_ok deps rfl (rb0.sp - 128#64) rb.x1 entry 2 pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩; sym_steps to 0x80; sym_bind_regs rb80
  refine reaches_forget_sp_u64 (rb0.sp - 128#64) rb.x1 (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_perm)
      (nhr_err80 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
        pa' sa' e rb0 rb80 hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb80 hcs) (by omega) (by omega)))

set_option linter.unusedSectionVars false in
theorem nhr_err310 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.NoHeaderReceived) (pa sa : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedNoHeaderReceivedAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedNoHeaderReceivedAtom.id chunkedNoHeaderReceivedCallOffs)
    (hmm : mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 128 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hcs0 : CsAboveX26 rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0x310#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗
        ChunkedNoHeaderReceivedPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x0 2 ∗ heap pa sa)
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv2d8 := veneerAt_of_all hven (off := 0x2d8); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 hsp0 hsp_bound
  have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 128 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb = { rb with sp := rb0.sp - 128#64 } := by cases rb; subst hrb_sp; rfl
  (conv in regsOwn _ => rw [hrb_eq]); sym_steps to 0x2d8; sym_bind_regs rbPush
  let entry : ProstStackEntry := ⟨rbPush.x1, rbPush.x2, rbPush.x3, rbPush.x4⟩
  have hpure_push : rbPush.x0 = rb0.sp - 128#64 ∧ rbPush.x1 = entry.msgPtr ∧ rbPush.x2 = entry.msgLen ∧
      rbPush.x3 = entry.fieldPtr ∧ rbPush.x4 = entry.fieldLen ∧ (2 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_step, hs_step⟩
  sym_call (err_push_wrap_u_ok deps rfl (rb0.sp - 128#64) rb.x0 entry 2 pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩; sym_steps to 0x80; sym_bind_regs rb80
  refine reaches_forget_sp_u64 (rb0.sp - 128#64) rb.x0 (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_perm)
      (nhr_err80 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
        pa' sa' e rb0 rb80 hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb80 hcs) (by omega) (by omega)))

set_option linter.unusedSectionVars false in
theorem nhr_err2ac (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.NoHeaderReceived) (initBytes : List (BitVec 8))
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedNoHeaderReceivedAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedNoHeaderReceivedAtom.id chunkedNoHeaderReceivedCallOffs)
    (hmm : mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 128 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hcs0 : CsAboveX26 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : 2 * prostErrStepPhys ≤ pa) (hs_step : 2 * prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - 2 * prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - 2 * prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0x2ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsTo (rb0.sp - 128#64) .full initBytes ∗
        ptsToUninit ((rb0.sp - 128#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗ ChunkedNoHeaderReceivedPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv2b0 := veneerAt_of_all hven (off := 0x2b0); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, hsp48, _, _⟩ := spFrame_align16 128 hsp0 hsp_bound; obtain ⟨hl48, hl8, hkind⟩ := hinit
  have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 128 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hp1 : prostErrStepPhys ≤ pa := by omega
  have hs1 : prostErrStepSlots ≤ sa := by omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x2b0
  sym_call (err_from_uninit_u_ok deps rfl (rb0.sp - 128#64) initBytes 2 pa sa)
  sym_steps to 0x2b8; sym_bind_regs rb2b8
  exact Reaches.mono_pre (by sep_perm) (nhr_err2b8 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
    physAvail slotsAvail rfl wt mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rb2b8
    hcode hven hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb2b8 hcs) (by omega) (by omega) (by omega) (by omega))

set_option linter.unusedSectionVars false in
theorem nhr_err398 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.NoHeaderReceived) (boxPtr : BitVec 64)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedNoHeaderReceivedAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedNoHeaderReceivedAtom.id chunkedNoHeaderReceivedCallOffs)
    (hmm : mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 128 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx0 : rb.x0 = rb0.sp - 128#64) (hcs0 : CsAboveX26 rb0 rb)
    (hp_step : 2 * prostErrStepPhys ≤ pa) (hs_step : 2 * prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - 2 * prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - 2 * prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0x398#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToU64 (rb0.sp - 128#64) .full boxPtr ∗ ptsToUninit ((rb0.sp - 128#64) + 8#64) 40 ∗
        SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗ ChunkedNoHeaderReceivedPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa)
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv398 := veneerAt_of_all hven (off := 0x398); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 hsp0 hsp_bound
  have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 128 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  let entry : ProstStackEntry := ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩
  have hpure_push : rb.x0 = rb0.sp - 128#64 ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ (1 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨hx0, rfl, rfl, rfl, rfl, by decide, by omega, by omega⟩
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_call (err_push_wrap_u_ok deps rfl (rb0.sp - 128#64) boxPtr entry 1 pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩; sym_steps to 0x2b8; sym_bind_regs rb2b8
  refine reaches_forget_sp_u64 (rb0.sp - 128#64) boxPtr (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_perm)
      (nhr_err2b8 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
        pa' sa' e rb0 rb2b8 hcode hven hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb2b8 hcs)
        (by omega) (by omega) (by omega) (by omega)))

end BaseExits

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedNHRBase
