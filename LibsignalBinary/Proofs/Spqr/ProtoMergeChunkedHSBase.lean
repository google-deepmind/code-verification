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
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Chunked::HeaderSent` Merge Base Helpers & Error Exits (`ProtoMergeChunkedHSBase`)

Pure nested-loop budget and vector-bound lemmas, niche framing helpers, loop context bundles, and
shared error-exit blocks for `V1State.Chunked.HeaderSent` `prost::encoding::message::merge` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHSBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_mono sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono_left sepConj_mono_right bupd_mono bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_remerge_eq length_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey skipField mergeMessage mergeOptMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin mergeMessageBin
  protoPrefixStep_unchunked_ekSent_mergeField protoPrefixStep_chunked_headerSent_mergeField)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn
  OptPolyEncoderPBOwn OptPolyDecoderPBOwn UnchunkedEkSentPBOwn ChunkedHeaderSentPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeAuthenticatorAtom mergePolyDecoderAtom
  mergePolyEncoderAtom mergeChunkedHeaderSentAtom mergeMessage_suffix ProstSubCursorOwn
  prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all
  mergeMessage_of_bin_some)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame144X25 spFrame_align16
  mergeMessageBin_of_loop spqrByteVecOwn_empty_of_hdr)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_err mergeOptMessage_ok spFrame_errOff)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (mergeMessage_count_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs polyDec_mergeMessage_pts_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs
  polyEnc_mergeMessage_pts_polys_le)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec
  SpqrProtoCodecDepsU err_from_uninit_u_ok err_push_wrap_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (UcEkSentFlexOwn
  ucEkSentStepCanon chunkedHSStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (InnerBudgetU)
open LibsignalBinary.Generated.Spqr (cst8_off48Atom)

@[expose] def chunkedHeaderSentCallOffs : List Nat :=
  [0x34, 0x74, 0xc0, 0x11c, 0x150, 0x188, 0x1a4, 0x1cc, 0x1ec, 0x230, 0x25c, 0x270, 0x31c, 0x344, 0x414, 0x43c]

@[expose] def chunkedHeaderSentMaxVecLen (m : V1State.Chunked.HeaderSent) : Nat :=
  Nat.max
    (match m.sendingEk with | none => 0 | some e => Nat.max e.pts.length e.polys.length)
    (match m.receivingCt1 with | none => 0 | some d => d.pts.length)

/-! ## 1. Pure `chunkedHeaderSentMaxVecLen` Bounds & Preservation -/

theorem sendingEk_pts_polys_le (m : V1State.Chunked.HeaderSent) :
    (m.sendingEk.getD default).pts.length ≤ chunkedHeaderSentMaxVecLen m ∧
      (m.sendingEk.getD default).polys.length ≤ chunkedHeaderSentMaxVecLen m := by
  unfold chunkedHeaderSentMaxVecLen
  cases m.sendingEk with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some e => exact ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),
                     Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)⟩

theorem receivingCt1_pts_le (m : V1State.Chunked.HeaderSent) :
    (m.receivingCt1.getD default).pts.length ≤ chunkedHeaderSentMaxVecLen m := by
  unfold chunkedHeaderSentMaxVecLen
  cases m.receivingCt1 with | none => exact Nat.zero_le _ | some d => exact Nat.le_max_right _ _

theorem chunkedHS_vec_after_sendingEk {wt : WireType} {m : V1State.Chunked.HeaderSent}
    {e' : PolynomialEncoder} {rest rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage PolynomialEncoder.mergeField wt (m.sendingEk.getD default) rest d = .ok (e', rest')) :
    chunkedHeaderSentMaxVecLen { m with sendingEk := some e' } + rest'.length ≤
      chunkedHeaderSentMaxVecLen m + rest.length := by
  have ⟨hpts, hpolys⟩ := polyEnc_mergeMessage_pts_polys_le hok
  have ⟨hle1, hle2⟩ := sendingEk_pts_polys_le m; have ⟨hlt, _⟩ := mergeMessage_suffix hok
  unfold chunkedHeaderSentMaxVecLen at *; dsimp only; simp only [Nat.max_def] at *; split_ifs at * <;> omega

theorem chunkedHS_vec_after_receivingCt1 {wt : WireType} {m : V1State.Chunked.HeaderSent}
    {dec' : PolynomialDecoder} {rest rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage PolynomialDecoder.mergeField wt (m.receivingCt1.getD default) rest d = .ok (dec', rest')) :
    chunkedHeaderSentMaxVecLen { m with receivingCt1 := some dec' } + rest'.length ≤
      chunkedHeaderSentMaxVecLen m + rest.length := by
  have hpts := polyDec_mergeMessage_pts_le hok
  have hle := receivingCt1_pts_le m; have ⟨hlt, _⟩ := mergeMessage_suffix hok
  unfold chunkedHeaderSentMaxVecLen at *; dsimp only; simp only [Nat.max_def] at *; split_ifs at * <;> omega

private theorem chunkedHS_mergeField_vec_step (m : V1State.Chunked.HeaderSent) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : V1State.Chunked.HeaderSent)
    (rest' : List (BitVec 8)) (hok : V1State.Chunked.HeaderSent.mergeField m tag wt rest d = .ok (m', rest')) :
    chunkedHeaderSentMaxVecLen m' + rest'.length ≤ chunkedHeaderSentMaxVecLen m + rest.length + 1 := by
  have hle := (protoPrefixStep_chunked_headerSent_mergeField m tag wt d).length_le hok
  unfold V1State.Chunked.HeaderSent.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeOptMessage V1State.Unchunked.EkSent.mergeField wt m.uc rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; unfold chunkedHeaderSentMaxVecLen; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte, mergeOptMessage] at hok
      rcases hm : mergeMessage PolynomialEncoder.mergeField wt (m.sendingEk.getD default) rest d with _ | ⟨e', r'⟩ <;>
        simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have := chunkedHS_vec_after_sendingEk hm; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : tag == 3#32
      · simp only [h3, ↓reduceIte, mergeOptMessage] at hok
        rcases hm : mergeMessage PolynomialDecoder.mergeField wt (m.receivingCt1.getD default) rest d with _ | ⟨dec', r'⟩ <;>
          simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; have := chunkedHS_vec_after_receivingCt1 hm; omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; omega

theorem chunkedHS_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.HeaderSent}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.HeaderSent.mergeField wt m bs d = .ok (m', rest')) :
    chunkedHeaderSentMaxVecLen m' + rest'.length ≤ chunkedHeaderSentMaxVecLen m + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_headerSent_mergeField chunkedHS_mergeField_vec_step hok

/-! ## 2. Stack-Scratch & Niche Framing Helpers -/

abbrev q0ZeroNeg1Bytes : List (BitVec 8) := leBytes64 0#64 ++ leBytes64 vecNoneNicheWord

theorem q0ZeroNeg1_w128_eq : leBytes128 (word128OfBytesLE q0ZeroNeg1Bytes 0) = q0ZeroNeg1Bytes := by decide

theorem uninit64_split16_48 (spFrame : BitVec 64) :
    ptsToUninit spFrame 64 = (ptsToUninit spFrame 16 ∗ ptsToUninit (spFrame + 16#64) 48) :=
  ptsToUninit_add (addr := spFrame) (m := 16) (n := 48) (by decide)

theorem uninit16_48_join64 (spFrame : BitVec 64) :
    (ptsToUninit spFrame 16 ∗ ptsToUninit (spFrame + 16#64) 48) = ptsToUninit spFrame 64 :=
  (uninit64_split16_48 spFrame).symm

theorem errOff16_uninit_tail (spFrame : BitVec 64) (n : Nat) :
    ptsToUninit ((spFrame + 16#64) + BitVec.ofNat 64 n) (48 - n) =
      ptsToUninit (spFrame + BitVec.ofNat 64 (16 + n)) (48 - n) := by
  have h : (spFrame + 16#64) + BitVec.ofNat 64 n = spFrame + BitVec.ofNat 64 (16 + n) := by
    rw [BitVec.add_assoc, show 16#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 16 + BitVec.ofNat 64 n from rfl,
        ← BitVec.ofNat_add]
  rw [h]

theorem spFrame144_bounds {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) (hsp : 144 ≤ sp.toNat) :
    (sp - 144#64).toNat % 16 = 0 ∧ (sp - 144#64).toNat + 16 ≤ 2 ^ 64 ∧
      ((sp - 144#64) + 16#64).toNat % 16 = 0 ∧ ((sp - 144#64) + 16#64).toNat + 48 ≤ 2 ^ 64 ∧
      ((sp - 144#64) + 16#64).toNat + 16 ≤ 2 ^ 64 ∧ ((sp - 144#64) + 16#64).toNat + 10 ≤ 2 ^ 64 := by
  have ⟨hal, h48, _, _⟩ := spFrame_align16 144 hsp0 hsp
  have herr := spFrame_errOff 144 16 hsp0 hsp
  exact ⟨hal, by omega, herr.1, herr.2.1, herr.2.2.1, herr.2.2.2⟩

theorem reaches_forget_sp16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) {bs16 : List (BitVec 8)}
    (hlen : bs16.length = 16) (hsplit : P ⊢ ptsTo p .full bs16 ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 16 ∗ R) post) : Reaches onExit pc P post := by
  have hu : ptsTo p .full bs16 ⊢ |==> ptsToUninit p 16 := by simpa [hlen] using ptsTo_uninit_of_full p bs16
  exact Reaches.bupd_left (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _))) hk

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

theorem optSlice_to_uninit (ptr : BitVec 64) (n : Nat) (tail : List (BitVec 8))
    (hn : 8 ≤ n) (hbound : n ≤ 8 + tail.length) (h128 : n ≤ 128) :
    (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full (tail.take (n - 8))) ⊢
      |==> ptsToUninit ptr n := by
  have htk : (tail.take (n - 8)).length = n - 8 := by simp; omega
  have hjoin := (ptsTo_append (addr := ptr) (dq := .full)
    (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail.take (n - 8)) (by rw [length_leBytes64, htk]; omega)).symm
  rw [length_leBytes64] at hjoin
  have hlen : (leBytes64 vecNoneNicheWord ++ tail.take (n - 8)).length = n := by
    rw [List.length_append, length_leBytes64, htk]; omega
  rw [hjoin]; simpa only [hlen] using ptsTo_uninit_of_full ptr (leBytes64 vecNoneNicheWord ++ tail.take (n - 8))

theorem reaches_optAuth_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)} (htail : tail.length = 40)
    (hsplit : P ⊢ (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 48 ∗ R) post) : Reaches onExit pc P post := by
  have htk : tail = tail.take 40 := by simp [htail]
  exact Reaches.bupd_left (Entails.trans hsplit (Entails.trans (sepConj_mono_left _
    (by rw [htk]; exact optSlice_to_uninit ptr 48 tail (by decide) (by omega) (by decide))) (bupd_frame_r _ _))) hk

theorem unchunkedEkSent_default_of_stps (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (tail40 : List (BitVec 8)) (hb : ptr.toNat + 0x50 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (ptr + 16#64) .full (leBytes128 (word128OfBytesLE q0ZeroNeg1Bytes 0)) ∗
      ptsTo (ptr + 32#64) .full tail40 ∗ ptsTo (ptr + 0x48#64) .full (leBytes64 0#64)) ⊢
      UnchunkedEkSentPBOwn block ptr .full default := by
  rw [q0ZeroNeg1_w128_eq]
  have hp0 : ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) =
      (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64) := by
    simpa [ptsToU64, length_leBytes64] using ptsTo_append (addr := ptr) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  have hp16 : ptsTo (ptr + 16#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) =
      (ptsToU64 (ptr + 16#64) .full 0#64 ∗ ptsToU64 (ptr + 0x18#64) .full vecNoneNicheWord) := by
    have h := ptsTo_append (addr := ptr + 16#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 vecNoneNicheWord) (by decide)
    rw [length_leBytes64, show (ptr + 16#64) + 8#64 = ptr + 0x18#64 by rw [BitVec.add_assoc]; rfl] at h; exact h
  rw [hp0, hp16]
  have hb_auth : (ptr + 0x18#64).toNat + 0x30 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by change ptr.toNat + 24 < 2 ^ 64; omega)]; change ptr.toNat + 24 + 48 ≤ 2 ^ 64; omega
  rw [show ptr + 32#64 = (ptr + 0x18#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  unfold UnchunkedEkSentPBOwn OptProtoAuthenticatorOwn; dsimp only [default, Inhabited.default]
  refine pure_sepConj_intro_left hb ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 16#64) .full 0#64) ∗
    ((ptsToU64 (ptr + 0x18#64) .full vecNoneNicheWord ∗ ptsTo ((ptr + 0x18#64) + 8#64) .full tail40) ∗
      ptsToU64 (ptr + 0x48#64) .full 0#64)) ?_
  refine sepConj_mono (spqrByteVecOwn_empty_of_hdr block ptr (by omega)) (sepConj_mono_left _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ tail40); exact pure_sepConj_intro_left ⟨hb_auth, ht40⟩ Entails.rfl

@[expose] def ByteVecTail (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp))

theorem byteVec_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ByteVecTail block ptr bs cap := by
  unfold SpqrByteVecOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap, hbnz, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine pure_sepConj_intro_left hcap (sepConj_mono_right _ ?_)
  unfold ByteVecTail; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hb24, hle, hbnz, hbc⟩ Entails.rfl

theorem byteVec_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8))
    (cap : Nat) (hcap : cap < 2 ^ 63) :
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ByteVecTail block ptr bs cap) ⊢
      SpqrByteVecOwn block ptr .full bs := by
  unfold ByteVecTail SpqrByteVecOwn
  rw [Carbon.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  rw [Carbon.sepConj_comm]; simp only [Carbon.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hbnz, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hb24, hle, hcap, hbnz, hbc⟩ ?_; unfold ptsToU64; sep_perm

theorem protoAuth_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (a : ProtoAuthenticator) :
    ProtoAuthenticatorOwn block ptr .full a ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63 ∧ ptr.toNat + 48 ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ByteVecTail block ptr a.rootKey cap ∗ SpqrByteVecOwn block (ptr + 24#64) .full a.macKey := by
  unfold ProtoAuthenticatorOwn; apply pure_sepConj_elim_left; intro hb48
  refine Entails.trans (sepConj_mono_left _ (byteVec_open block ptr a.rootKey)) ?_
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [Carbon.sepConj_assoc]; apply pure_sepConj_elim_left; intro hcap
  refine Entails.trans ?_ (sepExists_intro _ cap); exact pure_sepConj_intro_left ⟨hcap, hb48⟩ (by sep_perm)

theorem protoAuth_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (a : ProtoAuthenticator)
    (cap : Nat) (hcap : cap < 2 ^ 63) (hb48 : ptr.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ByteVecTail block ptr a.rootKey cap ∗ SpqrByteVecOwn block (ptr + 24#64) .full a.macKey) ⊢
      ProtoAuthenticatorOwn block ptr .full a := by
  unfold ProtoAuthenticatorOwn; refine pure_sepConj_intro_left hb48 ?_
  rw [← Carbon.sepConj_assoc]; exact sepConj_mono_left _ (byteVec_close block ptr a.rootKey cap hcap)

/-! ## 3. Nested-Loop Budget Helpers -/

theorem inner_exit_ok_field {bs rest innerRest0 cur_in : List (BitVec 8)} {innerLen : BitVec 64}
    {curM : V1State.Chunked.HeaderSent} {curU : V1State.Unchunked.EkSent}
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hir_sub : innerRest0 = bs.drop (bs.length - innerRest0.length)) (hir_le : innerRest0.length ≤ bs.length)
    (hcur_sub : cur_in = bs.drop (bs.length - cur_in.length))
    (hlen_in : innerLen.toNat ≤ innerRest0.length) (heq_in : cur_in.length = innerRest0.length - innerLen.toNat)
    (hloop_in : mergeLoopBin V1State.Unchunked.EkSent.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.EkSent.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97) :
    V1State.Chunked.HeaderSent.mergeField curM 1#32 .lengthDelimited rest 98 =
      .ok ({ curM with uc := some curU }, cur_in) := by
  have hsome_cur : mergeLoopBin V1State.Unchunked.EkSent.mergeField
      (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in
      (innerRest0.length - innerLen.toNat) 97 = some curU := by rw [mergeLoopBin.eq_def]; simp [heq_in]
  have hsome_bin : mergeMessageBin V1State.Unchunked.EkSent.mergeField .lengthDelimited
      (curM.uc.getD default) rest 97 = some (curU, innerRest0.drop innerLen.toNat) := by
    rw [mergeMessageBin_of_loop hdv_in hlen_in, hloop_in, hsome_cur]; rfl
  have hmm_in := mergeMessage_of_bin_some protoPrefixStep_unchunked_ekSent_mergeField hsome_bin
  have hdrop_eq : innerRest0.drop innerLen.toNat = cur_in := by rw [hir_sub, List.drop_drop, hcur_sub]; congr 1; omega
  rw [hdrop_eq] at hmm_in
  simp only [V1State.Chunked.HeaderSent.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_ok hmm_in, Bind.bind, Except.bind]

theorem hs_hout_err (curM : V1State.Chunked.HeaderSent) (rest : List (BitVec 8)) (ef : DecodeErr)
    (he : mergeMessage V1State.Unchunked.EkSent.mergeField .lengthDelimited (curM.uc.getD default) rest 98 = .error ef) :
    V1State.Chunked.HeaderSent.mergeField curM 1#32 .lengthDelimited rest 98 = .error ef := by
  simp only [V1State.Chunked.HeaderSent.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err he, Bind.bind, Except.bind]

theorem hs_hout_split (curM : V1State.Chunked.HeaderSent) (rest : List (BitVec 8))
    (nextM : V1State.Chunked.HeaderSent) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.HeaderSent.mergeField curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest')) :
    ∃ uFin, mergeMessage V1State.Unchunked.EkSent.mergeField .lengthDelimited (curM.uc.getD default) rest 98 = .ok (uFin, rest') := by
  simp only [V1State.Chunked.HeaderSent.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage, Bind.bind, Except.bind] at hok
  rcases hm : mergeMessage V1State.Unchunked.EkSent.mergeField .lengthDelimited (curM.uc.getD default) rest 98 with _ | ⟨uFin, r''⟩
  · simp [hm] at hok
  · rw [hm] at hok; simp only [Except.ok.injEq, Prod.mk.injEq] at hok
    exact ⟨uFin, by rw [hok.2]⟩

theorem hs_hcan_sc {mode : BudgetMode} {curM : V1State.Chunked.HeaderSent} {rest : List (BitVec 8)}
    {inF0 : Bool} (huc_can : mode = .canon → curM.uc = none ∧ inF0 = true) :
    mode = .canon → ∀ f' p s, chunkedHSStepCanon () curM 1#32 .lengthDelimited rest = some (f', p, s) →
      f' = () ∧ ∃ rf, mergeMsgCanon V1State.Unchunked.EkSent.mergeField ucEkSentStepCanon
        .lengthDelimited inF0 (curM.uc.getD default) rest 98 = some (rf, p, s) := by
  intro hcan f' p s hsc
  obtain ⟨hnone, hf0⟩ := huc_can hcan
  simp only [chunkedHSStepCanon, beq_self_eq_true, hnone, Option.isNone_none, Bool.and_self, ↓reduceIte] at hsc
  rw [hnone, hf0]; dsimp only [Option.getD]
  rcases hmc : mergeMsgCanon V1State.Unchunked.EkSent.mergeField ucEkSentStepCanon
      .lengthDelimited true default rest 98 with _ | ⟨rf, p0, s0⟩
  · simp [hmc] at hsc
  · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩

/-! ## 4. Context Bundles, Loop Invariant Abbreviations, & Shared Error Exits -/

section BaseExits

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.HeaderSent) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

abbrev hsPost (wt : WireType) (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (deps.stackNeedU 2 5600) ∗
    (prostMessageMergeUnifiedSpec ChunkedHeaderSentPBOwn ChunkedHeaderSentPBOwn
      V1State.Chunked.HeaderSent.mergeField
      heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99)
      (msgSlotsNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99)
      (deps.stackNeedU 2 5600)).post rb0 rb'

structure OuterCtx (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) : Prop where
  hcode : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderSentAtom pl
  hcode_pe : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl
  hcode_pd : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl
  hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl
  h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl
  hven : AtomNoVeneers pl mergeChunkedHeaderSentAtom.id chunkedHeaderSentCallOffs
  hven_pe : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs
  hven_pd : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs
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
    (curM : V1State.Chunked.HeaderSent) (cur rest innerRest0 : List (BitVec 8))
    (innerLen : BitVec 64) (inF0 : Bool) (curPhys curSlots : Nat) : Prop where
  hb176 : msgPtr.toNat + 0xb0 ≤ 2 ^ 64
  hcur_le : cur.length ≤ rest0.length
  hvec_cur : chunkedHeaderSentMaxVecLen curM + cur.length ≤ deps.maxVecCap
  hgt_out : rest0.length - len.toNat < cur.length
  hdk_out : decodeKey cur = .ok ((1#32, .lengthDelimited), rest)
  hdv_in : decodeVarint rest = .ok (innerLen, innerRest0)
  hir_sub : innerRest0 = bs.drop (bs.length - innerRest0.length)
  hir_le : innerRest0.length ≤ bs.length
  hlen_in : innerLen.toNat ≤ innerRest0.length
  huc_can : mode = .canon → curM.uc = none ∧ inF0 = true
  hloop_out : mergeLoopBin V1State.Chunked.HeaderSent.mergeField
      (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
    mergeLoopBin V1State.Chunked.HeaderSent.mergeField
      (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98
  hb : LoopBudgetU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon
    deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail
    () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots

abbrev HsOuterIH (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  ∀ (curM : V1State.Chunked.HeaderSent) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (rb : MachineRegs),
    cur.length - (rest0.length - len.toNat) ≤ fuel → cur.length ≤ rest0.length →
    chunkedHeaderSentMaxVecLen curM + cur.length ≤ deps.maxVecCap →
    rb.sp = rb0.sp - 144#64 → rb.x19 = bufPtrPtr → rb.x20 = msgPtr → rb.x21 = slicePtr →
    rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat) → rb.x23 = 1#64 → rb.x24 = 8#64 → CsAboveX25 rb0 rb →
    mergeLoopBin V1State.Chunked.HeaderSent.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
      mergeLoopBin V1State.Chunked.HeaderSent.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98 →
    LoopBudgetU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon
      deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail
      () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots →
    Reaches onExit (pl.atomAddr mergeChunkedHeaderSentAtom.id + 0xb0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsTo (rb0.sp - 144#64) .full q0ZeroNeg1Bytes ∗
        ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗ SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗
        ChunkedHeaderSentPBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (hsPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)

abbrev HsInnerIH (rest0 : List (BitVec 8)) (len : BitVec 64) (curM : V1State.Chunked.HeaderSent)
    (innerRest0 : List (BitVec 8)) (innerLen : BitVec 64) (inF0 : Bool) (curPhys curSlots : Nat) (rb0 : MachineRegs) (fuel_in : Nat) : Prop :=
  ∀ (curF : Bool) (curU : V1State.Unchunked.EkSent) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat) (rb : MachineRegs),
    cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in → cur_in.length ≤ innerRest0.length →
    rb.sp = rb0.sp - 144#64 → rb.x19 = bufPtrPtr → rb.x20 = msgPtr → rb.x21 = slicePtr →
    rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat) → rb.x23 = 1#64 → rb.x24 = 8#64 →
    rb.x25 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) → CsAboveX25 rb0 rb →
    mergeLoopBin V1State.Unchunked.EkSent.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.EkSent.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97 →
    InnerBudgetU mode V1State.Unchunked.EkSent.mergeField ucEkSentStepCanon
      deps.stepPhys deps.stepSlots curPhys curSlots inF0 (curM.uc.getD default)
      innerRest0 (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in →
    Reaches onExit (pl.atomAddr mergeChunkedHeaderSentAtom.id + 0x1dc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsTo (rb0.sp - 144#64) .full q0ZeroNeg1Bytes ∗
        ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗ SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗
        UcEkSentFlexOwn curF block msgPtr curU ∗
        OptPolyEncoderPBOwn block (msgPtr + 0x50#64) .full curM.sendingEk ∗
        OptPolyDecoderPBOwn block (msgPtr + 0x88#64) .full curM.receivingCt1 ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
      (hsPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)

theorem hs_err7c (_hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.HeaderSent) (pa' sa' : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderSentAtom pl)
    (hmm : mergeMessage V1State.Chunked.HeaderSent.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa')
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa') :
    Reaches onExit (pl.atomAddr mergeChunkedHeaderSentAtom.id + 0x7c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsToUninit (rb0.sp - 144#64) 16 ∗ ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedHeaderSentPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x1 3 ∗ heap pa' sa')
      (hsPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  have ⟨hsp_al, _, _, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
  unfold hsPost prostMessageMergeUnifiedSpec; rw [hmm]; rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  have hrb_eq : rb = { rb with sp := rb0.sp - 144#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sep_rw [Entails.of_eq (uninit16_48_join64 (rb0.sp - 144#64))]
  dsimp only [SavedFrame144X25]; sym_steps; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ mErr))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
  have hp := And.intro hpa' hsa'; sep_frame

theorem hs_err70 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.HeaderSent) (initBytes : List (BitVec 8))
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderSentAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedHeaderSentAtom.id chunkedHeaderSentCallOffs)
    (hmm : mergeMessage V1State.Chunked.HeaderSent.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedHeaderSentAtom.id + 0x70#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsToUninit (rb0.sp - 144#64) 16 ∗ ptsTo ((rb0.sp - 144#64) + 16#64) .full initBytes ∗
        ptsToUninit (((rb0.sp - 144#64) + 16#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedHeaderSentPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (hsPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv74 := veneerAt_of_all hven (off := 0x74); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, herr_al, herr48, _, _⟩ := spFrame144_bounds hsp0 hsp_bound; obtain ⟨hl48, hl8, hkind⟩ := hinit
  have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb = { rb with sp := rb0.sp - 144#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x74; sep_rw [Entails.of_eq (errOff16_uninit_tail (rb0.sp - 144#64) initBytes.length)]
  sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) initBytes 3 pa sa)
  sym_steps to 0x7c; sym_bind_regs rb7c
  exact Reaches.mono_pre (by sep_perm) (hs_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
    physAvail slotsAvail rfl wt mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rb7c
    hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb7c hcs) hpa' hsa')

theorem hs_err344 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.HeaderSent) (boxPtr : BitVec 64)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderSentAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedHeaderSentAtom.id chunkedHeaderSentCallOffs)
    (hmm : mergeMessage V1State.Chunked.HeaderSent.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hx0 : rb.x0 = (rb0.sp - 144#64) + 16#64) (hcs0 : CsAboveX25 rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedHeaderSentAtom.id + 0x344#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsTo (rb0.sp - 144#64) .full q0ZeroNeg1Bytes ∗
        ptsToU64 ((rb0.sp - 144#64) + 16#64) .full boxPtr ∗
        ptsToUninit (((rb0.sp - 144#64) + 16#64) + 8#64) 40 ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedHeaderSentPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 2 ∗ heap pa sa)
      (hsPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv344 := veneerAt_of_all hven (off := 0x344); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, herr_al, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
  have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  let entry : ProstStackEntry := ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩
  have hpure_push : rb.x0 = (rb0.sp - 144#64) + 16#64 ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ (2 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨hx0, rfl, rfl, rfl, rfl, by decide, hp_step, hs_step⟩
  have hrb_eq : rb = { rb with sp := rb0.sp - 144#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_call (err_push_wrap_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) boxPtr entry 2 pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
  have h24 : (rb0.sp - 144#64) + 16#64 + 8#64 = (rb0.sp - 144#64) + 24#64 := by rw [BitVec.add_assoc]; rfl
  sym_steps to 0x7c; sym_bind_regs rb7c
  refine reaches_forget_sp_u64 ((rb0.sp - 144#64) + 16#64) boxPtr
    (by rw [h24]; unfold ptsToU64 at *; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_sp16 (rb0.sp - 144#64) (by decide : q0ZeroNeg1Bytes.length = 16)
    (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
      (hs_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
        pa' sa' e rb0 rb7c hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb7c hcs) (by omega) (by omega)))

theorem hs_err324 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.HeaderSent) (pa sa : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderSentAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedHeaderSentAtom.id chunkedHeaderSentCallOffs)
    (hmm : mergeMessage V1State.Chunked.HeaderSent.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedHeaderSentAtom.id + 0x324#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsTo (rb0.sp - 144#64) .full q0ZeroNeg1Bytes ∗ ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedHeaderSentPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x1 2 ∗ heap pa sa)
      (hsPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have ⟨hsp_al, _, herr_al, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
  have hrb_eq : rb = { rb with sp := rb0.sp - 144#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x344; simp only [BitVec.add_assoc]; sym_bind_regs rb344
  have h24 : ((rb0.sp - 144#64) + 16#64) + 8#64 = (rb0.sp - 144#64) + 24#64 := by rw [BitVec.add_assoc]; rfl
  exact Reaches.mono_pre (by rw [h24]; unfold ptsToU64; sep_perm)
    (hs_err344 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
      rb.x1 pa sa e rb0 rb344 hcode hven hmm hsp0 hsp_bound rfl rfl (hcs0.of_step rb344) hp_step hs_step hpa' hsa')

theorem hs_err318 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.HeaderSent) (initBytes : List (BitVec 8))
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderSentAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedHeaderSentAtom.id chunkedHeaderSentCallOffs)
    (hmm : mergeMessage V1State.Chunked.HeaderSent.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : 2 * prostErrStepPhys ≤ pa) (hs_step : 2 * prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - 2 * prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - 2 * prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedHeaderSentAtom.id + 0x318#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsTo (rb0.sp - 144#64) .full q0ZeroNeg1Bytes ∗
        ptsTo ((rb0.sp - 144#64) + 16#64) .full initBytes ∗
        ptsToUninit (((rb0.sp - 144#64) + 16#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedHeaderSentPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (hsPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv31c := veneerAt_of_all hven (off := 0x31c); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, herr_al, herr48, _, _⟩ := spFrame144_bounds hsp0 hsp_bound; obtain ⟨hl48, hl8, hkind⟩ := hinit
  have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hp1 : prostErrStepPhys ≤ pa := (by omega); have hs1 : prostErrStepSlots ≤ sa := (by omega)
  have hrb_eq : rb = { rb with sp := rb0.sp - 144#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x31c; sep_rw [Entails.of_eq (errOff16_uninit_tail (rb0.sp - 144#64) initBytes.length)]
  sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) initBytes 2 pa sa)
  sym_steps to 0x324; sym_bind_regs rb324
  exact Reaches.mono_pre (by sep_perm) (hs_err324 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
    physAvail slotsAvail rfl wt mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rb324
    hcode hven hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb324 hcs) (by omega) (by omega) (by omega) (by omega))

theorem hs_err43c (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.HeaderSent) (boxPtr : BitVec 64)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderSentAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedHeaderSentAtom.id chunkedHeaderSentCallOffs)
    (hmm : mergeMessage V1State.Chunked.HeaderSent.mergeField wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hx0 : rb.x0 = (rb0.sp - 144#64) + 16#64) (hcs0 : CsAboveX25 rb0 rb)
    (hp_step : 2 * prostErrStepPhys ≤ pa) (hs_step : 2 * prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - 2 * prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - 2 * prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedHeaderSentAtom.id + 0x43c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsTo (rb0.sp - 144#64) .full q0ZeroNeg1Bytes ∗
        ptsToU64 ((rb0.sp - 144#64) + 16#64) .full boxPtr ∗
        ptsToUninit (((rb0.sp - 144#64) + 16#64) + 8#64) 40 ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedHeaderSentPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa)
      (hsPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv43c := veneerAt_of_all hven (off := 0x43c); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, herr_al, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
  have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  let entry : ProstStackEntry := ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩
  have hpure_push : rb.x0 = (rb0.sp - 144#64) + 16#64 ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ (1 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨hx0, rfl, rfl, rfl, rfl, by decide, by omega, by omega⟩
  have hrb_eq : rb = { rb with sp := rb0.sp - 144#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_call (err_push_wrap_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) boxPtr entry 1 pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
  have h24 : (rb0.sp - 144#64) + 16#64 + 8#64 = (rb0.sp - 144#64) + 24#64 := by rw [BitVec.add_assoc]; rfl
  sym_steps to 0x324; sym_bind_regs rb324
  refine reaches_forget_sp_u64 ((rb0.sp - 144#64) + 16#64) boxPtr
    (by rw [h24]; unfold ptsToU64 at *; sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
      (hs_err324 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
        pa' sa' e rb0 rb324 hcode hven hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb324 hcs)
        (by omega) (by omega) (by omega) (by omega)))

end BaseExits

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHSBase
