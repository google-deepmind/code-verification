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
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Chunked::KeysSampled` Merge Base Helpers & Error Exits (`ProtoMergeChunkedKSBase`)

Shared stack-frame (`144` B), niche framing, pure nested-loop & vector-bound lemmas, and base error
exits (`0x80`, `0x78`, `0x314`, `0x308`, `0x438`, `0x36c`) for
`prost::encoding::message::merge<V1State.Chunked.KeysSampled>` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKSBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved emp
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono_left sepConj_mono_right bupd_mono bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add length_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialEncoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint decodeKey skipField
  mergeMessage mergeOptMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin mergeMessageBin
  protoPrefixStep_unchunked_headerSent_mergeField protoPrefixStep_chunked_keysSampled_mergeField)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptPolyEncoderPBOwn
  ChunkedKeysSampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeAuthenticatorAtom mergePolyEncoderAtom
  mergeChunkedKeysSampledAtom ProstSubCursorOwn prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all
  mergeMessage_of_bin_some)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame144X25
  mergeMessageBin_of_loop)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_err mergeOptMessage_ok spFrame_errOff)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (mergeMessage_count_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs polyEnc_mergeMessage_pts_polys_le)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec
  SpqrProtoCodecDepsU err_from_uninit_u_ok err_push_wrap_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (UcHdrSentFlexOwn
  ucHeaderSentStepCanon chunkedKSStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (InnerBudgetU)
open LibsignalBinary.Generated.Spqr (cst16_off30Atom cst8_off48Atom)

@[expose] def chunkedKeysSampledCallOffs : List Nat :=
  [0x34, 0x7c, 0xc0, 0x124, 0x164, 0x184, 0x1a8, 0x1c8, 0x224, 0x248, 0x25c, 0x270, 0x30c, 0x334, 0x410, 0x438]

@[expose] def chunkedKeysSampledMaxVecLen (m : V1State.Chunked.KeysSampled) : Nat :=
  match m.sendingHdr with
  | none => 0
  | some e => Nat.max e.pts.length e.polys.length

/-! ## 1. Pure `sendingHdr` Vector-Bound Preservation -/

theorem sendingHdr_getD_bounds (m : V1State.Chunked.KeysSampled) :
    (m.sendingHdr.getD default).pts.length ≤ chunkedKeysSampledMaxVecLen m ∧
      (m.sendingHdr.getD default).polys.length ≤ chunkedKeysSampledMaxVecLen m := by
  rcases h : m.sendingHdr with _ | e
  · simp [chunkedKeysSampledMaxVecLen, h]; exact ⟨by decide, by decide⟩
  · simp [chunkedKeysSampledMaxVecLen, h]

theorem chunkedKS_mergeField_vec_step (m : V1State.Chunked.KeysSampled) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat)
    (m' : V1State.Chunked.KeysSampled) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.KeysSampled.mergeField m tag wt rest d = .ok (m', rest')) :
    chunkedKeysSampledMaxVecLen m' + rest'.length ≤ chunkedKeysSampledMaxVecLen m + rest.length + 1 := by
  have hle := (protoPrefixStep_chunked_keysSampled_mergeField m tag wt d).length_le hok
  unfold V1State.Chunked.KeysSampled.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.HeaderSent.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; dsimp only [chunkedKeysSampledMaxVecLen] at *; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte, mergeOptMessage] at hok
      rcases hm : mergeMessage PolynomialEncoder.mergeField wt (m.sendingHdr.getD default) rest d with _ | ⟨e', r'⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩
      have ⟨hpts, hpolys⟩ := polyEnc_mergeMessage_pts_polys_le hm
      have ⟨hb1, hb2⟩ := sendingHdr_getD_bounds m
      have hmax : Nat.max e'.pts.length e'.polys.length ≤ chunkedKeysSampledMaxVecLen m + (rest.length - r'.length) :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      change Nat.max e'.pts.length e'.polys.length + r'.length ≤ chunkedKeysSampledMaxVecLen m + rest.length + 1
      omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; omega

theorem chunkedKS_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.KeysSampled}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.KeysSampled.mergeField wt m bs d = .ok (m', rest')) :
    chunkedKeysSampledMaxVecLen m' + rest'.length ≤ chunkedKeysSampledMaxVecLen m + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_keysSampled_mergeField chunkedKS_mergeField_vec_step hok

/-! ## 2. Stack-Frame (`144` B) & Niche Framing Helpers -/

theorem spFrame144_bounds {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) (hsp : 144 ≤ sp.toNat) :
    (sp - 144#64).toNat % 16 = 0 ∧ (sp - 144#64).toNat + 144 ≤ 2 ^ 64 ∧
      ((sp - 144#64) + 16#64).toNat % 16 = 0 ∧ ((sp - 144#64) + 16#64).toNat + 48 ≤ 2 ^ 64 ∧
      ((sp - 144#64) + 16#64).toNat + 16 ≤ 2 ^ 64 ∧ ((sp - 144#64) + 16#64).toNat + 10 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 144#64).toNat = sp.toNat - 144 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp)]; rfl
  have herr := spFrame_errOff 144 16 hsp0 hsp
  exact ⟨by omega, by omega, herr.1, herr.2.1, herr.2.2.1, herr.2.2.2⟩

theorem sp144_err_offs (sp0 : BitVec 64) :
    (sp0 - 144#64) + 24#64 = ((sp0 - 144#64) + 16#64) + 8#64 ∧
    (sp0 - 144#64) + 25#64 = ((sp0 - 144#64) + 16#64) + 9#64 ∧
    (sp0 - 144#64) + 26#64 = ((sp0 - 144#64) + 16#64) + 10#64 ∧
    ((sp0 - 144#64) + 25#64) + 1#64 = ((sp0 - 144#64) + 16#64) + 10#64 ∧
    (sp0 - 144#64) + 32#64 = ((sp0 - 144#64) + 16#64) + 16#64 ∧
    ((sp0 - 144#64) + 24#64) + 8#64 = ((sp0 - 144#64) + 16#64) + 16#64 := by
  refine ⟨by rw [BitVec.add_assoc]; rfl, by rw [BitVec.add_assoc]; rfl, by rw [BitVec.add_assoc]; rfl,
    by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl, by rw [BitVec.add_assoc]; rfl,
    by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl⟩

theorem w0_from_x8 {wt_f : WireType} {keyVal : BitVec 64}
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) :
    (BitVec.zeroExtend 64 ((keyVal &&& 7#64).truncate 32)).truncate 8 = wt_f.toU32.truncate 8 := by
  rw [hwt_tr8]; apply BitVec.eq_of_toNat_eq; simp

theorem uninit64_split (spFrame : BitVec 64) :
    ptsToUninit spFrame 64 = (ptsToUninit spFrame 16 ∗ ptsToUninit (spFrame + 16#64) 48) :=
  ptsToUninit_add (addr := spFrame) (m := 16) (n := 48) (by decide)

theorem uninit64_join (spFrame : BitVec 64) :
    (ptsToUninit spFrame 16 ∗ ptsToUninit (spFrame + 16#64) 48) = ptsToUninit spFrame 64 :=
  (uninit64_split spFrame).symm

theorem reaches_forget_sp16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) {bs16 : List (BitVec 8)}
    (hlen : bs16.length = 16) (hsplit : P ⊢ ptsTo p .full bs16 ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 16 ∗ R) post) : Reaches onExit pc P post := by
  have hu : ptsTo p .full bs16 ⊢ |==> ptsToUninit p 16 := by simpa [hlen] using ptsTo_uninit_of_full p bs16
  exact Reaches.bupd_left (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _))) hk

theorem errOff16_uninit_tail (spFrame : BitVec 64) (n : Nat) :
    ptsToUninit ((spFrame + 16#64) + BitVec.ofNat 64 n) (48 - n) =
      ptsToUninit (spFrame + BitVec.ofNat 64 (16 + n)) (48 - n) := by
  rw [BitVec.add_assoc, show 16#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 16 + BitVec.ofNat 64 n from rfl,
      ← BitVec.ofNat_add]

private theorem forget_err16_u64 (spFrame w : BitVec 64) :
    (ptsTo (spFrame + 16#64) .full (leBytes64 w) ∗ ptsToUninit (spFrame + 24#64) 40) ⊢
      |==> ptsToUninit (spFrame + 16#64) 48 := by
  have h24 : spFrame + 24#64 = (spFrame + 16#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  have h1 : ptsTo (spFrame + 16#64) .full (leBytes64 w) ⊢ |==> ptsToUninit (spFrame + 16#64) 8 := by
    simpa [length_leBytes64] using ptsTo_uninit_of_full (spFrame + 16#64) (leBytes64 w)
  rw [h24, ptsToUninit_add (addr := spFrame + 16#64) (m := 8) (n := 40) (by decide)]
  exact Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _)

theorem reaches_forget_err_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spFrame w : BitVec 64)
    (hsplit : P ⊢ (ptsTo (spFrame + 16#64) .full (leBytes64 w) ∗ ptsToUninit (spFrame + 24#64) 40) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spFrame + 16#64) 48 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hsplit
    (Entails.trans (sepConj_mono_left _ (forget_err16_u64 spFrame w)) (bupd_frame_r _ _))) hk

theorem reaches_optAuth_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)} (htail : tail.length = 40)
    (hsplit : P ⊢ (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 48 ∗ R) post) : Reaches onExit pc P post := by
  have hjoin := (ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail)
    (by rw [length_leBytes64, htail]; decide)).symm
  rw [length_leBytes64] at hjoin
  have hu : (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢ |==> ptsToUninit ptr 48 := by
    rw [hjoin]; simpa [List.length_append, length_leBytes64, htail] using ptsTo_uninit_of_full ptr (leBytes64 vecNoneNicheWord ++ tail)
  exact Reaches.bupd_left (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _))) hk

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
  unfold ProtoAuthenticatorOwn; apply pure_sepConj_elim_left; intro hb48
  conv in SpqrByteVecOwn block ptr .full a.rootKey => unfold SpqrByteVecOwn
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [Carbon.sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap, hbnz, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine pure_sepConj_intro_left hcap ?_
  rw [Carbon.sepConj_assoc]; refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ bufPtr))
  exact pure_sepConj_intro_left ⟨hb48, hb24, hle, hbnz, hbc⟩ (by sep_perm)

theorem protoAuth_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (a : ProtoAuthenticator)
    (cap : Nat) (hcap : cap < 2 ^ 63) :
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ProtoAuthTail block ptr a cap) ⊢
      ProtoAuthenticatorOwn block ptr .full a := by
  unfold ProtoAuthTail ProtoAuthenticatorOwn; rw [Carbon.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  rw [Carbon.sepConj_comm]; simp only [Carbon.sepConj_assoc]; apply pure_sepConj_elim_left
  rintro ⟨hb48, hb24, hle, hbnz, hbc⟩; refine pure_sepConj_intro_left hb48 ?_
  conv in SpqrByteVecOwn block ptr .full a.rootKey => unfold SpqrByteVecOwn
  rw [Carbon.sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ cap)
  rw [Carbon.sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [Carbon.sepConj_assoc]; refine pure_sepConj_intro_left ⟨hb24, hle, hcap, hbnz, hbc⟩ ?_
  unfold ptsToU64; sep_perm

@[expose] def ByteVecTail (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  ∃ₛ bufPtr : BitVec 64, ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ (if (Dfrac.full : Dfrac) = .full then
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp))

theorem byteVec_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ByteVecTail block ptr bs cap := by
  unfold SpqrByteVecOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap, hbnz, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine pure_sepConj_intro_left hcap ?_
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ bufPtr))
  exact pure_sepConj_intro_left ⟨hb24, hle, hbnz, hbc⟩ (by sep_perm)

theorem byteVec_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8))
    (cap : Nat) (hcap : cap < 2 ^ 63) :
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ByteVecTail block ptr bs cap) ⊢
      SpqrByteVecOwn block ptr .full bs := by
  unfold ByteVecTail SpqrByteVecOwn; rw [Carbon.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  rw [Carbon.sepConj_comm]; try simp only [Carbon.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hbnz, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  try simp only [Carbon.sepConj_assoc]
  refine pure_sepConj_intro_left ⟨hb24, hle, hcap, hbnz, hbc⟩ ?_; unfold ptsToU64; sep_perm

@[expose] def NestedVecTail (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (vecs : List (List (BitVec 8))) (cap : Nat) : SepProp :=
  ∃ₛ bufPtr : BitVec 64, ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
    (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full vecs ∗ (if (Dfrac.full : Dfrac) = .full then
      ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗ block bufPtr (cap * 24) else emp))

theorem nestedVec_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (vecs : List (List (BitVec 8))) :
    SpqrNestedByteVecOwn block ptr .full vecs ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ NestedVecTail block ptr vecs cap := by
  unfold SpqrNestedByteVecOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap24, hbnz, hal, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine pure_sepConj_intro_left (by omega) ?_
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ bufPtr))
  exact pure_sepConj_intro_left ⟨hb24, hle, hcap24, hbnz, hal, hbc⟩ (by sep_perm)

theorem nestedVec_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (vecs : List (List (BitVec 8))) (cap : Nat) :
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ NestedVecTail block ptr vecs cap) ⊢
      SpqrNestedByteVecOwn block ptr .full vecs := by
  unfold NestedVecTail SpqrNestedByteVecOwn; rw [Carbon.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  rw [Carbon.sepConj_comm]; try simp only [Carbon.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap24, hbnz, hal, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  try simp only [Carbon.sepConj_assoc]
  refine pure_sepConj_intro_left ⟨hb24, hle, hcap24, hbnz, hal, hbc⟩ ?_; unfold ptsToU64; sep_perm

/-! ## 3. Pure Nested-Loop & Canonical Step Helpers -/

theorem inner_exit_ok_field {bs rest innerRest0 cur_in : List (BitVec 8)} {innerLen : BitVec 64}
    {curM : V1State.Chunked.KeysSampled} {curU : V1State.Unchunked.HeaderSent}
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hir_sub : innerRest0 = bs.drop (bs.length - innerRest0.length)) (hir_le : innerRest0.length ≤ bs.length)
    (hcur_sub : cur_in = bs.drop (bs.length - cur_in.length))
    (hlen_in : innerLen.toNat ≤ innerRest0.length) (heq_in : cur_in.length = innerRest0.length - innerLen.toNat)
    (hloop_in : mergeLoopBin V1State.Unchunked.HeaderSent.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.HeaderSent.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97) :
    V1State.Chunked.KeysSampled.mergeField curM 1#32 .lengthDelimited rest 98 =
      .ok ({ curM with uc := some curU }, cur_in) := by
  have hsome_cur : mergeLoopBin V1State.Unchunked.HeaderSent.mergeField
      (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in
      (innerRest0.length - innerLen.toNat) 97 = some curU := by rw [mergeLoopBin.eq_def]; simp [heq_in]
  have hsome_bin : mergeMessageBin V1State.Unchunked.HeaderSent.mergeField .lengthDelimited
      (curM.uc.getD default) rest 97 = some (curU, innerRest0.drop innerLen.toNat) := by
    rw [mergeMessageBin_of_loop hdv_in hlen_in, hloop_in, hsome_cur]; rfl
  have hmm_in := mergeMessage_of_bin_some protoPrefixStep_unchunked_headerSent_mergeField hsome_bin
  have hdrop_eq : innerRest0.drop innerLen.toNat = cur_in := by rw [hir_sub, List.drop_drop, hcur_sub]; congr 1; omega
  rw [hdrop_eq] at hmm_in
  simp only [V1State.Chunked.KeysSampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_ok hmm_in, Bind.bind, Except.bind]

theorem ks_hout_err (curM : V1State.Chunked.KeysSampled) (rest : List (BitVec 8)) (ef : DecodeErr)
    (he : mergeMessage V1State.Unchunked.HeaderSent.mergeField .lengthDelimited (curM.uc.getD default) rest 98 = .error ef) :
    V1State.Chunked.KeysSampled.mergeField curM 1#32 .lengthDelimited rest 98 = .error ef := by
  simp only [V1State.Chunked.KeysSampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err he, Bind.bind, Except.bind]

theorem ks_hout_split (curM : V1State.Chunked.KeysSampled) (rest : List (BitVec 8))
    (nextM : V1State.Chunked.KeysSampled) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.KeysSampled.mergeField curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest')) :
    ∃ uFin, mergeMessage V1State.Unchunked.HeaderSent.mergeField .lengthDelimited (curM.uc.getD default) rest 98 = .ok (uFin, rest') := by
  simp only [V1State.Chunked.KeysSampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage, Bind.bind, Except.bind] at hok
  rcases hm : mergeMessage V1State.Unchunked.HeaderSent.mergeField .lengthDelimited (curM.uc.getD default) rest 98 with _ | ⟨uFin, r''⟩
  · simp [hm] at hok
  · rw [hm] at hok; simp only [Except.ok.injEq, Prod.mk.injEq] at hok
    exact ⟨uFin, by rw [hok.2]⟩

theorem ks_hcan_sc {mode : BudgetMode} {curM : V1State.Chunked.KeysSampled} {rest : List (BitVec 8)}
    {inF0 : Bool × Bool} (huc_can : mode = .canon → curM.uc = none ∧ inF0 = (true, true)) :
    mode = .canon → ∀ f' p s, chunkedKSStepCanon () curM 1#32 .lengthDelimited rest = some (f', p, s) →
      f' = () ∧ ∃ rf, mergeMsgCanon V1State.Unchunked.HeaderSent.mergeField ucHeaderSentStepCanon
        .lengthDelimited inF0 (curM.uc.getD default) rest 98 = some (rf, p, s) := by
  intro hcan f' p s hsc
  obtain ⟨hnone, hf0⟩ := huc_can hcan
  simp only [chunkedKSStepCanon, beq_self_eq_true, hnone, Option.isNone_none, Bool.and_self, ↓reduceIte] at hsc
  rw [hnone, hf0]; dsimp only [Option.getD]
  rcases hmc : mergeMsgCanon V1State.Unchunked.HeaderSent.mergeField ucHeaderSentStepCanon
      .lengthDelimited (true, true) default rest 98 with _ | ⟨rf, p0, s0⟩
  · simp [hmc] at hsc
  · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩

/-! ## 4. Context Bundles, Loop Invariants, & Shared Error Exits -/

section BaseExits

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.KeysSampled) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

abbrev ksPost (wt : WireType) (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (deps.stackNeedU 2 5600) ∗
    (prostMessageMergeUnifiedSpec ChunkedKeysSampledPBOwn ChunkedKeysSampledPBOwn
      V1State.Chunked.KeysSampled.mergeField
      heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99)
      (msgSlotsNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99)
      (deps.stackNeedU 2 5600)).post rb0 rb'

structure OuterCtx (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) : Prop where
  hcode : ctx ⊢ CodeAtomLoaded mergeChunkedKeysSampledAtom pl
  hcode_pe : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl
  hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl
  h_ro16 : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl
  h_ro : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl
  hven : AtomNoVeneers pl mergeChunkedKeysSampledAtom.id chunkedKeysSampledCallOffs
  hven_pe : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs
  hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs
  hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots
  hsp0 : rb0.sp.toNat % 16 = 0
  hsp_bound : 144 ≤ rb0.sp.toNat
  hbs_max : bs.length ≤ deps.maxWireLen
  hdv0 : decodeVarint bs = .ok (len, rest0)
  hr0_sub : rest0 = bs.drop (bs.length - rest0.length)
  hr0_le : rest0.length ≤ bs.length
  hlen_le : len.toNat ≤ rest0.length

structure InnerCtx {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (_oc : OuterCtx deps bs rest0 len rb0)
    (curM : V1State.Chunked.KeysSampled) (cur rest innerRest0 : List (BitVec 8))
    (innerLen : BitVec 64) (inF0 : Bool × Bool) (curPhys curSlots : Nat) : Prop where
  hcur_le : cur.length ≤ rest0.length
  hvec_cur : chunkedKeysSampledMaxVecLen curM + cur.length ≤ deps.maxVecCap
  hgt_out : rest0.length - len.toNat < cur.length
  hdk_out : decodeKey cur = .ok ((1#32, .lengthDelimited), rest)
  hdv_in : decodeVarint rest = .ok (innerLen, innerRest0)
  hir_sub : innerRest0 = bs.drop (bs.length - innerRest0.length)
  hir_le : innerRest0.length ≤ bs.length
  hlen_in : innerLen.toNat ≤ innerRest0.length
  huc_can : mode = .canon → curM.uc = none ∧ inF0 = (true, true)
  hloop_out : mergeLoopBin V1State.Chunked.KeysSampled.mergeField
      (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
    mergeLoopBin V1State.Chunked.KeysSampled.mergeField
      (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98
  hb : LoopBudgetU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon
    deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail
    () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots

abbrev KsOuterIH (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  ∀ (curM : V1State.Chunked.KeysSampled) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (rb : MachineRegs),
    cur.length - (rest0.length - len.toNat) ≤ fuel → cur.length ≤ rest0.length →
    chunkedKeysSampledMaxVecLen curM + cur.length ≤ deps.maxVecCap →
    rb.sp = rb0.sp - 144#64 → rb.x19 = bufPtrPtr → rb.x20 = msgPtr → rb.x21 = slicePtr →
    rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat) → rb.x23 = 1#64 → rb.x24 = 8#64 → CsAboveX25 rb0 rb →
    mergeLoopBin V1State.Chunked.KeysSampled.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
      mergeLoopBin V1State.Chunked.KeysSampled.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98 →
    LoopBudgetU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon
      deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail
      () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots →
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0xb0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsTo (rb0.sp - 144#64) .full cst16_off30Atom.bytes ∗
        ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗ SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗
        ChunkedKeysSampledPBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)

abbrev KsInnerIH (rest0 : List (BitVec 8)) (len : BitVec 64) (curM : V1State.Chunked.KeysSampled)
    (innerRest0 : List (BitVec 8)) (innerLen : BitVec 64) (inF0 : Bool × Bool) (curPhys curSlots : Nat) (rb0 : MachineRegs) (fuel_in : Nat) : Prop :=
  ∀ (curF : Bool × Bool) (curU : V1State.Unchunked.HeaderSent) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat) (rb : MachineRegs),
    cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in → cur_in.length ≤ innerRest0.length →
    rb.sp = rb0.sp - 144#64 → rb.x19 = bufPtrPtr → rb.x20 = msgPtr → rb.x21 = slicePtr →
    rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat) → rb.x23 = 1#64 → rb.x24 = 8#64 →
    rb.x25 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) → CsAboveX25 rb0 rb →
    mergeLoopBin V1State.Unchunked.HeaderSent.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.HeaderSent.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97 →
    InnerBudgetU mode V1State.Unchunked.HeaderSent.mergeField ucHeaderSentStepCanon
      deps.stepPhys deps.stepSlots curPhys curSlots inF0 (curM.uc.getD default) innerRest0
      (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in →
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x1b8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsTo (rb0.sp - 144#64) .full cst16_off30Atom.bytes ∗
        ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗ SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗
        ⌜msgPtr.toNat + 0xa0 ≤ 2 ^ 64⌝ ∗
        UcHdrSentFlexOwn curF block msgPtr curU ∗
        OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full curM.sendingHdr ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)

set_option linter.unusedSectionVars false in
theorem ks_err80 (_hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.KeysSampled) (pa' sa' : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedKeysSampledAtom pl)
    (hmm : mergeMessage V1State.Chunked.KeysSampled.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa')
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa') :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x80#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsToUninit (rb0.sp - 144#64) 16 ∗ ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedKeysSampledPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x0 3 ∗ heap pa' sa')
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  have ⟨hsp_al, _, _, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
  sep_rw [Entails.of_eq (uninit64_join (rb0.sp - 144#64))]
  unfold ksPost prostMessageMergeUnifiedSpec; rw [hmm]
  rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 144#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  dsimp only [SavedFrame144X25]; sym_steps; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ mErr))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
  have hp := And.intro hpa' hsa'; sep_frame

set_option linter.unusedSectionVars false in
theorem ks_err78 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.KeysSampled) (initBytes : List (BitVec 8))
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedKeysSampledAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedKeysSampledAtom.id chunkedKeysSampledCallOffs)
    (hmm : mergeMessage V1State.Chunked.KeysSampled.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x78#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsToUninit (rb0.sp - 144#64) 16 ∗ ptsTo ((rb0.sp - 144#64) + 16#64) .full initBytes ∗
        ptsToUninit (((rb0.sp - 144#64) + 16#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedKeysSampledPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv7c := veneerAt_of_all hven (off := 0x7c); have hstk := deps.baseCalleeStack_bounds
  have ⟨_, _, hsp_al, hsp48, _, _⟩ := spFrame144_bounds hsp0 hsp_bound; obtain ⟨hl48, hl8, hkind⟩ := hinit
  have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 144 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 144#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x7c; sep_rw [Entails.of_eq (errOff16_uninit_tail (rb0.sp - 144#64) initBytes.length)]
  sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) initBytes 3 pa sa); sym_bind_regs rb80
  exact Reaches.mono_pre (by sep_perm) (ks_err80 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
    physAvail slotsAvail rfl wt mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rb80
    hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb80 hcs) hpa' hsa')

set_option linter.unusedSectionVars false in
theorem ks_err314 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.KeysSampled) (pa sa : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedKeysSampledAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedKeysSampledAtom.id chunkedKeysSampledCallOffs)
    (hmm : mergeMessage V1State.Chunked.KeysSampled.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x314#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsToUninit (rb0.sp - 144#64) 16 ∗ ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedKeysSampledPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x1 2 ∗ heap pa sa)
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv334 := veneerAt_of_all hven (off := 0x334); have hstk := deps.baseCalleeStack_bounds
  have ⟨_, _, hsp_al, hsp48, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
  have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 144 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 144#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x334; sym_bind_regs rbPush
  let entry : ProstStackEntry := ⟨rbPush.x1, rbPush.x2, rbPush.x3, rbPush.x4⟩
  have hpure_push : rbPush.x0 = (rb0.sp - 144#64) + 16#64 ∧ rbPush.x1 = entry.msgPtr ∧ rbPush.x2 = entry.msgLen ∧
      rbPush.x3 = entry.fieldPtr ∧ rbPush.x4 = entry.fieldLen ∧ (2 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_step, hs_step⟩
  sym_call (err_push_wrap_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) rb.x1 entry 2 pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩; sym_steps to 0x80; sym_bind_regs rb80
  refine reaches_forget_err_u64 (rb0.sp - 144#64) rb.x1 (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_perm)
      (ks_err80 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
        pa' sa' e rb0 rb80 hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb80 hcs) (by omega) (by omega)))

set_option linter.unusedSectionVars false in
theorem ks_err308 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.KeysSampled) (initBytes : List (BitVec 8))
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedKeysSampledAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedKeysSampledAtom.id chunkedKeysSampledCallOffs)
    (hmm : mergeMessage V1State.Chunked.KeysSampled.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : 2 * prostErrStepPhys ≤ pa) (hs_step : 2 * prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - 2 * prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - 2 * prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x308#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsToUninit (rb0.sp - 144#64) 16 ∗ ptsTo ((rb0.sp - 144#64) + 16#64) .full initBytes ∗
        ptsToUninit (((rb0.sp - 144#64) + 16#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedKeysSampledPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv30c := veneerAt_of_all hven (off := 0x30c); have hstk := deps.baseCalleeStack_bounds
  have ⟨_, _, hsp_al, hsp48, _, _⟩ := spFrame144_bounds hsp0 hsp_bound; obtain ⟨hl48, hl8, hkind⟩ := hinit
  have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 144 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have ⟨hp1, hs1⟩ : prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa := by omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 144#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x30c; sep_rw [Entails.of_eq (errOff16_uninit_tail (rb0.sp - 144#64) initBytes.length)]
  sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) initBytes 2 pa sa)
  sym_steps to 0x314; sym_bind_regs rb314
  exact Reaches.mono_pre (by sep_perm) (ks_err314 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
    physAvail slotsAvail rfl wt mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rb314
    hcode hven hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb314 hcs) (by omega) (by omega) (by omega) (by omega))

set_option linter.unusedSectionVars false in
theorem ks_err438 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.KeysSampled) (boxPtr : BitVec 64)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedKeysSampledAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedKeysSampledAtom.id chunkedKeysSampledCallOffs)
    (hmm : mergeMessage V1State.Chunked.KeysSampled.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hx0 : rb.x0 = (rb0.sp - 144#64) + 16#64) (hcs0 : CsAboveX25 rb0 rb)
    (hp_step : 2 * prostErrStepPhys ≤ pa) (hs_step : 2 * prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - 2 * prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - 2 * prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x438#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsToUninit (rb0.sp - 144#64) 16 ∗ ptsToU64 ((rb0.sp - 144#64) + 16#64) .full boxPtr ∗
        ptsToUninit ((rb0.sp - 144#64) + 24#64) 40 ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedKeysSampledPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa)
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv438 := veneerAt_of_all hven (off := 0x438); have hstk := deps.baseCalleeStack_bounds
  have ⟨_, _, hsp_al, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
  have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 144 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  let entry : ProstStackEntry := ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩
  have hpure_push : rb.x0 = (rb0.sp - 144#64) + 16#64 ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ (1 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨hx0, rfl, rfl, rfl, rfl, by decide, by omega, by omega⟩
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 144#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  try rw [show (rb0.sp - 144#64) + 24#64 = ((rb0.sp - 144#64) + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  sym_call (err_push_wrap_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) boxPtr entry 1 pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩; sym_steps to 0x314; sym_bind_regs rb314
  refine reaches_forget_err_u64 (rb0.sp - 144#64) boxPtr (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_perm)
      (ks_err314 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
        pa' sa' e rb0 rb314 hcode hven hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb314 hcs)
        (by omega) (by omega) (by omega) (by omega)))

set_option linter.unusedSectionVars false in
theorem ks_err36c (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.KeysSampled) (pa sa : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedKeysSampledAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedKeysSampledAtom.id chunkedKeysSampledCallOffs)
    (hmm : mergeMessage V1State.Chunked.KeysSampled.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x36c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsToUninit (rb0.sp - 144#64) 16 ∗ ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedKeysSampledPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x0 2 ∗ heap pa sa)
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv334 := veneerAt_of_all hven (off := 0x334); have hstk := deps.baseCalleeStack_bounds
  have ⟨_, _, hsp_al, hsp48, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
  have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 144 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 144#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x334; sym_bind_regs rbPush
  let entry : ProstStackEntry := ⟨rbPush.x1, rbPush.x2, rbPush.x3, rbPush.x4⟩
  have hpure_push : rbPush.x0 = (rb0.sp - 144#64) + 16#64 ∧ rbPush.x1 = entry.msgPtr ∧ rbPush.x2 = entry.msgLen ∧
      rbPush.x3 = entry.fieldPtr ∧ rbPush.x4 = entry.fieldLen ∧ (2 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_step, hs_step⟩
  sym_call (err_push_wrap_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) rb.x0 entry 2 pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩; sym_steps to 0x80; sym_bind_regs rb80
  refine reaches_forget_err_u64 (rb0.sp - 144#64) rb.x0 (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_perm)
      (ks_err80 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
        pa' sa' e rb0 rb80 hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb80 hcs) (by omega) (by omega)))

end BaseExits

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKSBase
