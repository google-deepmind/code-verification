/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` V1 Arms A Base (`ProtoEncodeStateV1ABase`)

Shared jump-table arm combinators (`stateVecCap_open_byte`, `reaches_open_v1_tagged`,
`Dfrac`-polymorphic option peek lemmas, shared tail call blocks) and CPS arm proofs for
`keysUnsampled` (`+0x768`) and `ct1Sampled` (`+0xa3c`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1ABase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
  sepExists_intro pure_sepConj_intro_left sepConj_mono_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeKey encodeUint64Field
  encodeMessage encodeOptMessage)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen varintLen_bounds)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptProtoAuthenticatorOwn
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedKeysUnsampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (pqRatchetEncodeToVecAtom veneer_none_of_all
  SpqrByteVecCapOwn encodeMessage_length)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (encodeVarint_len_pos bv64_cap_ne_len bv64_ofNat_add_one)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (encodeKey_1_varint encodeKey_1_lenDelim
  VecCapFacts spqrByteVecCapOwn_close_byte)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (ubfm_lsr6 hw_clz_lsr6_eq_varintLen msg_wrap_eq
  msg_wrap_ls_false adds_ofNat_hs_false enc_len_uc_keys_unsampled_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (prost_msg_encode_authenticator_ok
  prost_msg_encode_poly_decoder_ok prost_msg_encode_poly_encoder_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (StateEncEnv V1Word0Spec SimdD8To15Eq SavedRegs144
  encodeUint64Field_zero u64Field_split
  cmn_one_cap_eq_false cmn_two_cap_eq_false spqrByteVecCapOwn_open_byte
  reaches_peek_byteVec reaches_peek_polyEncoder reaches_peek_polyDecoder)

/-! ## 1. Shared Buffer, Peek/Unpeek, Arithmetic, & Tail-Call Helpers -/

theorem reaches_to_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (k : ∃ Q_rest, Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post ∧ (rest ⊢ Q_rest)) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  let ⟨_, hh, hp⟩ := k; reaches_perm_from_2nd hh hp

theorem reaches_front_to_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ A ∗ rest) post) :
    Reaches onExit pc (A ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) h

theorem simd144_call {rb r0 r_pre rb_ret : MachineRegs} (hd : SimdD8To15Eq rb r0)
    (hcs : CalleeSavedPreserved r_pre rb_ret) (hpre : r_pre.simd = r0.simd := by rfl) :
    SimdD8To15Eq rb rb_ret := by
  rcases hd with ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨by rw [hcs.d8_eq, hpre, h8], by rw [hcs.d9_eq, hpre, h9],
    by rw [hcs.d10_eq, hpre, h10], by rw [hcs.d11_eq, hpre, h11],
    by rw [hcs.d12_eq, hpre, h12], by rw [hcs.d13_eq, hpre, h13],
    by rw [hcs.d14_eq, hpre, h14], by rw [hcs.d15_eq, hpre, h15]⟩

theorem saved144_mk {rb r0 r' : MachineRegs} (hd : SimdD8To15Eq rb r0)
    (hsp : r'.sp = rb.sp - 144#64 := by rfl) (hsimd : r'.simd = r0.simd := by rfl) :
    SavedRegs144 rb r' := by
  rcases hd with ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨hsp, ⟨by rw [hsimd, h8], by rw [hsimd, h9], by rw [hsimd, h10], by rw [hsimd, h11],
    by rw [hsimd, h12], by rw [hsimd, h13], by rw [hsimd, h14], by rw [hsimd, h15]⟩⟩

theorem pack_pure_3rd {A B X Rest : SepProp} {P : Prop} (hp : P) {LHS : SepProp}
    (hperm : LHS ⊢ X ∗ A ∗ B ∗ Rest) : LHS ⊢ A ∗ B ∗ (⌜P⌝ ∗ X) ∗ Rest :=
  Entails.trans hperm
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hp Entails.rfl)) (by sep_perm))

theorem encodeOptMessage_none {M : Type} (f : M → List (BitVec 8)) (tag : BitVec 32) :
    encodeOptMessage f tag none = [] := rfl
theorem encodeOptMessage_some {M : Type} (f : M → List (BitVec 8)) (tag : BitVec 32) (m : M) :
    encodeOptMessage f tag (some m) = encodeMessage f tag m := rfl

theorem sp0_add_20 (sp0 : BitVec 64) : (sp0 + 0x18#64) + 8#64 = sp0 + 0x20#64 := by rw [BitVec.add_assoc]; rfl
theorem sp0_add_28 (sp0 : BitVec 64) : (sp0 + 0x18#64) + 16#64 = sp0 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
theorem self_80_8 (p : BitVec 64) : (p + 0x80#64) + 8#64 = p + 0x88#64 := by rw [BitVec.add_assoc]; rfl

theorem msg_wrap_hi_false {inner : Nat} (hfit : 1 + varintLen (BitVec.ofNat 64 inner) + inner < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner)) <
      BitVec.ofNat 64 inner + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner)) + 1#64) = false) : False := by
  simp only [decide_eq_false_iff_not, msg_wrap_eq, BitVec.lt_def, BitVec.toNat_ofNat] at h
  have := (varintLen_bounds (BitVec.ofNat 64 inner)).2; omega

theorem adds_opt_hs_false {a b : Nat} (hfit : a + b < 2 ^ 64)
    (h : decide (18446744073709551616 ≤ (BitVec.ofNat 64 b).toNat + (BitVec.ofNat 64 a).toNat) = true) :
    False := adds_ofNat_hs_false (by omega : b + a < 2 ^ 64) h

theorem stateVecCap_open_byte {sp0 bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (hvf : VecCapFacts (sp0 + 0x18#64) bufPtr cap) (hle : curBs.length + 1 ≤ cap) :
    SpqrByteVecCapOwn (sp0 + 0x18#64) bufPtr cap curBs ⊢
      ptsToU64 (sp0 + 0x18#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sp0 + 0x20#64) .full bufPtr ∗
      ptsToU64 (sp0 + 0x28#64) .full (BitVec.ofNat 64 curBs.length) ∗ ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) 1 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1)) := by
  have h := spqrByteVecCapOwn_open_byte curBs hvf hle; rwa [sp0_add_20 sp0, sp0_add_28 sp0] at h

theorem stateVecCap_close_byte {sp0 bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvf : VecCapFacts (sp0 + 0x18#64) bufPtr cap) (hle : curBs.length + 1 ≤ cap) :
    (ptsToU64 (sp0 + 0x18#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sp0 + 0x20#64) .full bufPtr ∗
      ptsToU64 (sp0 + 0x28#64) .full (BitVec.ofNat 64 curBs.length + 1#64) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full [b] ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
      SpqrByteVecCapOwn (sp0 + 0x18#64) bufPtr cap (curBs ++ [b]) := by
  have h := spqrByteVecCapOwn_close_byte curBs b hvf hle; rwa [sp0_add_20 sp0, sp0_add_28 sp0] at h

theorem reaches_open_v1_tagged {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D Frame : SepProp} {P : List (BitVec 8) → Prop}
    {W Chunked : SepProp} {T : List (BitVec 8) → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ v1Rest : SepProp, ((Chunked ∗ v1Rest) ⊢ (∃ₛ tail, ⌜P tail⌝ ∗ W ∗ Chunked ∗ T tail)) →
      Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ Chunked ∗ v1Rest ∗ Frame) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (∃ₛ tail, ⌜P tail⌝ ∗ W ∗ Chunked ∗ T tail) ∗ Frame) post := by
  refine Reaches.mono_pre (by sep_perm : _ ⊢ (∃ₛ tail, ⌜P tail⌝ ∗ W ∗ Chunked ∗ T tail) ∗ (A ∗ B ∗ C ∗ D ∗ Frame)) ?_
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
  have hrep : (Chunked ∗ (W ∗ T tail)) ⊢ (∃ₛ t, ⌜P t⌝ ∗ W ∗ Chunked ∗ T t) := by
    refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hp (by sep_perm)
  exact Reaches.mono_pre (by sep_perm) (hk (W ∗ T tail) hrep)

theorem msg_wrap_split {M : Type} (encRaw : M → List (BitVec 8)) {tag : BitVec 32}
    {k : BitVec 8} (m : M) (curBs : List (BitVec 8)) {cap : Nat}
    (hkey : encodeKey tag .lengthDelimited = [k])
    (hfit : curBs.length + (encodeMessage encRaw tag m).length ≤ cap) :
    encodeMessage encRaw tag m = [k] ++ encodeVarint (BitVec.ofNat 64 (encRaw m).length) ++ encRaw m ∧
    curBs.length + 1 ≤ cap ∧
    (curBs ++ [k]).length + (encodeVarint (BitVec.ofNat 64 (encRaw m).length)).length ≤ cap ∧
    ((curBs ++ [k]) ++ encodeVarint (BitVec.ofNat 64 (encRaw m).length)).length + (encRaw m).length ≤ cap := by
  have heq : encodeMessage encRaw tag m = [k] ++ encodeVarint (BitVec.ofNat 64 (encRaw m).length) ++ encRaw m := by
    unfold encodeMessage; dsimp only; rw [hkey]
  have _ := encodeVarint_len_pos (BitVec.ofNat 64 (encRaw m).length)
  rw [heq, List.length_append, List.length_append, List.length_singleton] at hfit
  refine ⟨heq, by omega, ?_, ?_⟩ <;> (simp only [List.length_append, List.length_singleton]; omega)

theorem reaches_peek_niche_none {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Frame : SepProp} {P : List (BitVec 8) → Prop} (p nw : BitVec 64) (dq : Dfrac)
    {post : BitVec 64 → SepProp}
    (hk : ∀ rest : SepProp, ((ptsToU64 p dq nw ∗ rest) ⊢ (∃ₛ t, ⌜P t⌝ ∗ ptsToU64 p dq nw ∗ ptsTo (p + 8#64) dq t)) →
      Reaches onExit pc (ptsToU64 p dq nw ∗ rest ∗ Frame) post) :
    Reaches onExit pc ((∃ₛ t, ⌜P t⌝ ∗ ptsToU64 p dq nw ∗ ptsTo (p + 8#64) dq t) ∗ Frame) post := by
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
  have hrep : (ptsToU64 p dq nw ∗ ptsTo (p + 8#64) dq tail) ⊢
      (∃ₛ t, ⌜P t⌝ ∗ ptsToU64 p dq nw ∗ ptsTo (p + 8#64) dq t) := by
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left hp Entails.rfl
  exact Reaches.mono_pre (by sep_perm) (hk _ hrep)

theorem reaches_peek_optPolyEncoder {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialEncoder) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptPolyEncoderPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptPolyEncoderPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none => exact reaches_peek_niche_none p vecNoneNicheWord dq fun r hr => hk _ r (by decide) hr
  | some pb => exact reaches_peek_polyEncoder p dq pb Entails.rfl fun c r hc hr => hk _ r (cmn_one_cap_eq_false hc) hr

theorem reaches_peek_optPolyDecoder {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialDecoder) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptPolyDecoderPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptPolyDecoderPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none => exact reaches_peek_niche_none p vecNoneNicheWord dq fun r hr => hk _ r (by decide) hr
  | some pb => exact reaches_peek_polyDecoder p dq pb Entails.rfl fun c r hc hr => hk _ r (cmn_one_cap_eq_false hc) hr

theorem reaches_peek_optAuth_spec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option ProtoAuthenticator) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptProtoAuthenticatorOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 2#64 == 0#64) = false → (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none => exact reaches_peek_niche_none p vecNoneNicheWord dq fun r hr => hk _ r (by decide) (by decide) hr
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; rw [Carbon.sepConj_assoc]
    refine Reaches.pure_left fun hp => reaches_peek_byteVec p dq a.rootKey (by sep_frame; exact Entails.rfl)
      fun cap vrest hcap hvrep => ?_
    let rest := vrest ∗ SpqrByteVecOwn block (p + 24#64) dq a.macKey
    have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq (some a) := by
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, rest]
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep)
    exact Reaches.mono_pre (by dsimp only [rest]; sep_perm)
      (hk _ rest (cmn_two_cap_eq_false hcap) (cmn_one_cap_eq_false hcap) hrep)

theorem reaches_peek_optUcKeysUnsampled {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.KeysUnsampled) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptUnchunkedKeysUnsampledPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 2#64 == 0#64) = opt.isNone →
      (∀ u, opt = some u → (w + 1#64 == 0#64) = u.auth.isNone) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedKeysUnsampledPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none =>
    exact reaches_peek_niche_none p nicheMinus2Word dq fun r hr =>
      hk _ r (by decide) (by intro _ h; cases h) hr
  | some u =>
    dsimp only [OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn]; rw [Carbon.sepConj_assoc]
    refine Reaches.pure_left fun hp => reaches_peek_optAuth_spec p dq u.auth (by sep_frame; exact Entails.rfl)
      fun w arest hw2 hw1 harep => ?_
    let rest := arest ∗ ptsToU64 (p + 0x30#64) dq u.epoch
    have hrep : (ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedKeysUnsampledPBOwn block p dq (some u) := by
      dsimp only [OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn, rest]
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq w ∗ arest) ∗ _) (sepConj_mono_left _ harep)
    exact Reaches.mono_pre (by dsimp only [rest]; sep_perm)
      (hk w rest hw2 (by intro _ hu; cases hu; exact hw1) hrep)

theorem reaches_peek_optUcEkCt1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.EkSentCt1Received) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptUnchunkedEkSentCt1ReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedEkSentCt1ReceivedPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none => exact reaches_peek_niche_none p vecNoneNicheWord dq fun r hr => hk _ r (by decide) hr
  | some u =>
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]; rw [Carbon.sepConj_assoc]
    refine Reaches.pure_left fun hp => reaches_peek_byteVec p dq u.dk (by sep_frame; exact Entails.rfl)
      fun cap vrest hcap hvrep => ?_
    let rest := vrest ∗ SpqrByteVecOwn block (p + 0x18#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (p + 0x30#64) dq u.auth ∗ ptsToU64 (p + 0x60#64) dq u.epoch
    have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ OptUnchunkedEkSentCt1ReceivedPBOwn block p dq (some u) := by
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn, rest]
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep)
    exact Reaches.mono_pre (by dsimp only [rest]; sep_perm) (hk _ rest (cmn_one_cap_eq_false hcap) hrep)

theorem reaches_peek_optUcCt1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1Sent) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptUnchunkedCt1SentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt1SentPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none => exact reaches_peek_niche_none p vecNoneNicheWord dq fun r hr => hk _ r (by decide) hr
  | some u =>
    dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]; rw [Carbon.sepConj_assoc]
    refine Reaches.pure_left fun hp => reaches_peek_byteVec p dq u.hdr (by sep_frame; exact Entails.rfl)
      fun cap vrest hcap hvrep => ?_
    let rest := vrest ∗ SpqrByteVecOwn block (p + 0x18#64) dq u.es ∗ SpqrByteVecOwn block (p + 0x30#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (p + 0x48#64) dq u.auth ∗ ptsToU64 (p + 0x78#64) dq u.epoch
    have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ OptUnchunkedCt1SentPBOwn block p dq (some u) := by
      dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn, rest]
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep)
    exact Reaches.mono_pre (by dsimp only [rest]; sep_perm) (hk _ rest (cmn_one_cap_eq_false hcap) hrep)

theorem v1_tail_poly_dec_tag3_aac_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (pdPtr outVecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pd : PolynomialDecoder) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded pqRatchetEncodeToVecAtom pl)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hfit : curBs.length + (encodeMessage PolynomialDecoder.encodeRaw 3#32 pd).length ≤ cap)
    (hs : SavedRegs144 rb r) (hx1 : r.x1 = pdPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeMessage PolynomialDecoder.encodeRaw 3#32 pd) ∗
          PolynomialDecoderPBOwn block pdPtr dq pd ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xaac#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        PolynomialDecoderPBOwn block pdPtr dq pd ∗ Rest) post := by
  have hvab4 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xab4); have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x1 := pdPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx1 hx27; subst hsp_r hx1 hx27; rfl]
  sym_steps
  sym_call (prost_msg_encode_poly_decoder_ok block 3#32 pdPtr (rb.sp - 144#64 + 0x18#64) bufPtr
    dq pd cap curBs env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
  sym_steps to 0x710; exact reaches_to_frame ⟨_, hk _ (saved144_mk (simd144_call hs.2 hcs)) rfl, by sep_perm⟩

theorem v1_tail_poly_dec_tag2_1168_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (pdPtr outVecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pd : PolynomialDecoder) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded pqRatchetEncodeToVecAtom pl)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hfit : curBs.length + (encodeMessage PolynomialDecoder.encodeRaw 2#32 pd).length ≤ cap)
    (hs : SavedRegs144 rb r) (hx1 : r.x1 = pdPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeMessage PolynomialDecoder.encodeRaw 2#32 pd) ∗
          PolynomialDecoderPBOwn block pdPtr dq pd ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1168#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        PolynomialDecoderPBOwn block pdPtr dq pd ∗ Rest) post := by
  have hv1170 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1170); have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x1 := pdPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx1 hx27; subst hsp_r hx1 hx27; rfl]
  sym_steps
  sym_call (prost_msg_encode_poly_decoder_ok block 2#32 pdPtr (rb.sp - 144#64 + 0x18#64) bufPtr
    dq pd cap curBs env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
  sym_steps to 0x710; exact reaches_to_frame ⟨_, hk _ (saved144_mk (simd144_call hs.2 hcs)) rfl, by sep_perm⟩

theorem v1_tail_poly_enc_1648_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (pePtr outVecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pe : PolynomialEncoder) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded pqRatchetEncodeToVecAtom pl)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hfit : curBs.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pe).length ≤ cap)
    (hs : SavedRegs144 rb r) (hx0 : r.x0 = pePtr) (hx1 : r.x1 = rb.sp - 144#64 + 0x18#64) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pe) ∗
          PolynomialEncoderPBOwn block pePtr dq pe ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1648#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        PolynomialEncoderPBOwn block pePtr dq pe ∗ Rest) post := by
  have hv1648 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1648); have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1
  rw [show r = { r with sp := rb.sp - 144#64, x0 := pePtr, x1 := rb.sp - 144#64 + 0x18#64, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx0 hx1 hx27; subst hsp_r hx0 hx1 hx27; rfl]
  sym_call (prost_msg_encode_poly_encoder_ok block pePtr (rb.sp - 144#64 + 0x18#64) bufPtr
    dq pe cap curBs env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
  sym_steps to 0x710; exact reaches_to_frame ⟨_, hk _ (saved144_mk (simd144_call hs.2 hcs)) rfl, by sep_perm⟩

/-! ## 2. Arm `+0x768`: `V1State.InnerState.keysUnsampled` (`v1_arm_keys_unsampled_768_ok`) -/

section KeysUnsampledStages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (env : StateEncEnv onExit pl ctx) (block : BitVec 64 → Nat → SepProp)
  (selfPtr : BitVec 64) {outVecPtr bufPtr : BitVec 64} (dq : Dfrac) {cap extraStack : Nat}
  {rb : MachineRegs} {post : BitVec 64 → SepProp}
include env

private theorem keys_unsampled_at_d00 {w19 : BitVec 64} (u : V1State.Unchunked.KeysUnsampled)
    (curBs outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hup : (selfPtr + 0x88#64).toNat + 0x38 ≤ 2 ^ 64) (hw1 : (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hfit : curBs.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap)
    (hout : curBs ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          UnchunkedKeysUnsampledPBOwn block (selfPtr + 0x88#64) dq u ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xd00#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptProtoAuthenticatorOwn block (selfPtr + 0x88#64) dq u.auth ∗
        ptsToU64 (selfPtr + 0xb8#64) dq u.epoch ∗ TailRest) post := by
  rcases u with ⟨epoch, auth⟩
  have hcode := env.code_self; have hvd10 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xd10)
  have hab8 : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx27; subst hsp_r hx19 hx20 hx27; rfl]
  sym_steps; cases auth with
  | none =>
    dsimp only [Option.isNone] at hw1; sym_branch hbr
    rw [encodeOptMessage_none, List.append_nil] at hout; subst hout
    apply reaches_to_frame; refine ⟨_, hk _ (saved144_mk hs.2) rfl, ?_⟩
    dsimp only [UnchunkedKeysUnsampledPBOwn]; rw [hab8]; exact pack_pure_3rd hup (by sep_perm)
  | some a =>
    dsimp only [Option.isNone] at hw1; sym_branch hbr
    rw [encodeOptMessage_some] at hfit hout; subst hout; dsimp only [OptProtoAuthenticatorOwn]; sym_steps
    sym_call (prost_msg_encode_authenticator_ok block (selfPtr + 0x88#64)
      (rb.sp - 144#64 + 0x18#64) bufPtr dq a cap curBs env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
    sym_steps to 0x710; apply reaches_to_frame
    refine ⟨_, hk _ (saved144_mk (simd144_call hs.2 hcs)) rfl, ?_⟩
    dsimp only [UnchunkedKeysUnsampledPBOwn, OptProtoAuthenticatorOwn]; rw [hab8]
    exact pack_pure_3rd hup (by sep_perm)

private theorem keys_unsampled_at_ccc {w19 : BitVec 64} (u : V1State.Unchunked.KeysUnsampled)
    (bs3 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hw1 : (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hfit3 : bs3.length + (encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap)
    (hout3 : bs3 ++ (encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          UnchunkedKeysUnsampledPBOwn block (selfPtr + 0x88#64) dq u ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xccc#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs3 ∗
        UnchunkedKeysUnsampledPBOwn block (selfPtr + 0x88#64) dq u ∗ TailRest) post := by
  have hcode := env.code_self; have hvcfc := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xcfc)
  have hab8 : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx27; subst hsp_r hx19 hx20 hx27; rfl]
  sym_open_inv UnchunkedKeysUnsampledPBOwn as ⟨hup⟩; rw [hab8]; sym_steps; sym_branch hcbz
  · have hep0 : u.epoch = 0#64 := by simpa using hcbz
    rw [hep0, encodeUint64Field_zero, List.nil_append] at hout3; rw [hep0, encodeUint64Field_zero] at hfit3
    exact reaches_to_frame ⟨_, keys_unsampled_at_d00 env block selfPtr dq u bs3 outBs _ TailRest
      hsp0_al hextra hup hw1 (by omega) hout3 (saved144_mk hs.2) rfl rfl rfl hk, by sep_perm⟩
  · have hep_ne : u.epoch ≠ 0#64 := by simpa using hcbz
    rcases u64Field_split encodeKey_1_varint hep_ne hfit3 with ⟨hep_eq, hfit_ep⟩
    have _ := encodeVarint_len_pos u.epoch
    sep_rw [stateVecCap_open_byte bs3 hvf (by omega)]; sym_steps; sym_branch hcap_ep
    · exact absurd (by simpa using hcap_ep) (bv64_cap_ne_len (by omega) (by omega))
    · sym_steps; sep_rw [stateVecCap_close_byte bs3 0x08#8 hvf (by omega)]
      sym_call (env.enc_varint_ok u.epoch (rb.sp - 144#64 + 0x18#64) bufPtr cap (bs3 ++ [0x08#8]))
      have hd5 := simd144_call hs.2 hcs
      have hout4 : ((bs3 ++ [0x08#8]) ++ encodeVarint u.epoch) ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth = outBs := by
        rw [hep_eq] at hout3; simpa [List.append_assoc] using hout3
      exact reaches_to_frame ⟨_, keys_unsampled_at_d00 env block selfPtr dq u _ outBs _ TailRest
        hsp0_al hextra hup hw1 (by rw [List.length_append, List.length_append, List.length_singleton]; rw [hep_eq, List.length_append, List.length_singleton] at hfit3; omega)
        hout4 (saved144_mk hd5) rfl rfl rfl hk, by sep_perm⟩

private theorem keys_unsampled_at_c98 {w19 : BitVec 64} (u : V1State.Unchunked.KeysUnsampled)
    (bs2 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hw1 : (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hfit_inner : bs2.length + (encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u).length ≤ cap)
    (hout : bs2 ++ encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          UnchunkedKeysUnsampledPBOwn block (selfPtr + 0x88#64) dq u ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xc98#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
        UnchunkedKeysUnsampledPBOwn block (selfPtr + 0x88#64) dq u ∗ TailRest) post := by
  have hcode := env.code_self; have hvcc0 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xcc0)
  have hvcc8 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xcc8)
  have hraw_len : V1State.Unchunked.KeysUnsampled.encodedLen u = (V1State.Unchunked.KeysUnsampled.encodeRaw u).length := rfl
  rcases msg_wrap_split V1State.Unchunked.KeysUnsampled.encodeRaw u bs2 encodeKey_1_lenDelim hfit_inner
    with ⟨hum_eq, hbs2_1, hbs2_v, hbs3_raw⟩
  rw [List.length_append, List.length_singleton] at hbs2_v
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx27; subst hsp_r hx19 hx20 hx27; rfl]
  sep_rw [stateVecCap_open_byte bs2 hvf hbs2_1]; sym_steps; sym_branch hcap_eq
  · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
  · sym_steps; sep_rw [stateVecCap_close_byte bs2 0x0a#8 hvf hbs2_1]
    sym_call (enc_len_uc_keys_unsampled_ok block (selfPtr + 0x88#64) dq u env.ctx_len)
    have hd3 := simd144_call hs.2 hcs
    sym_open_inv as ⟨hx0_2⟩; rw [hx0_2, hraw_len]; sym_steps
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodeRaw u).length)
      (rb.sp - 144#64 + 0x18#64) bufPtr cap (bs2 ++ [0x0a#8]))
    have hd4 := simd144_call hd3 hcs
    have hraw_def : V1State.Unchunked.KeysUnsampled.encodeRaw u =
        encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := rfl
    have hout3 : ((bs2 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodeRaw u).length)) ++
        (encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) = outBs := by
      rw [← hraw_def]; rw [hum_eq] at hout; simpa [List.append_assoc] using hout
    have hlen_eq : (V1State.Unchunked.KeysUnsampled.encodeRaw u).length =
        (encodeUint64Field 1#32 u.epoch).length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length := by
      unfold V1State.Unchunked.KeysUnsampled.encodeRaw; exact List.length_append
    exact reaches_to_frame ⟨_, keys_unsampled_at_ccc env block selfPtr dq u _ outBs _ TailRest
      hsp0_al hextra hvf hcap62 hw1 (by omega) hout3 (saved144_mk hd4) rfl rfl rfl hk, by sep_perm⟩

private theorem keys_unsampled_at_c60 {w19 : BitVec 64} (u : V1State.Unchunked.KeysUnsampled)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hw1 : (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hfit_var : bs1.length +
      (encodeVarint (BitVec.ofNat 64 (encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u).length)).length +
      (encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u).length)) ++
      encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          UnchunkedKeysUnsampledPBOwn block (selfPtr + 0x88#64) dq u ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xc60#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        UnchunkedKeysUnsampledPBOwn block (selfPtr + 0x88#64) dq u ∗ TailRest) post := by
  have hcode := env.code_self; have hvc64 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xc64)
  have hvc94 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xc94)
  have hm_len := encodeMessage_length V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u ⟨by decide, by decide⟩
  have hraw_len : V1State.Unchunked.KeysUnsampled.encodedLen u = (V1State.Unchunked.KeysUnsampled.encodeRaw u).length := rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx27; subst hsp_r hx19 hx20 hx27; rfl]
  sym_steps; sym_call (enc_len_uc_keys_unsampled_ok block (selfPtr + 0x88#64) dq u env.ctx_len)
  have hd1 := simd144_call hs.2 hcs
  sym_open_inv as ⟨hx0_1⟩; rw [hx0_1, hraw_len]; sym_steps; sym_branch hls
  · rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hls; exact False.elim (msg_wrap_ls_false (by omega) hls)
  · sym_steps; conv => arg 3; arg 2; arg 1; rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_len]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u).length)
      (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1)
    have hd2 := simd144_call hd1 hcs
    exact reaches_to_frame ⟨_, keys_unsampled_at_c98 env block selfPtr dq u _ outBs _ TailRest
      hsp0_al hextra hvf hcap62 hw1 hfit_inner hout (saved144_mk hd2) rfl rfl rfl hk, by sep_perm⟩

end KeysUnsampledStages

/-- Jump-table arm `+0x768`: `V1State.InnerState.keysUnsampled`. -/
theorem v1_arm_keys_unsampled_768_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.KeysUnsampled) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (_hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.keysUnsampled c)⟩).length ≤ cap)
    (hcap62 : cap < 2 ^ 62) (_hw0 : V1Word0Spec ⟨some (.keysUnsampled c)⟩ v1Word0)
    (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (_hx21 : r0.x21 = selfPtr + 0x80#64)
    (hx27 : r0.x27 = outVecPtr) (_hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.keysUnsampled c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.keysUnsampled c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x768#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.keysUnsampled c)⟩ ∗ Frame) post := by
  rcases c with ⟨uc⟩
  have hcode := env.code_self
  rcases msg_wrap_split V1State.Chunked.KeysUnsampled.encodeRaw ⟨uc⟩ curBs encodeKey_1_lenDelim hfit
    with ⟨hv1_eq, hfit1, hfit_var, hfit_inner⟩
  dsimp only [V1StatePBOwn]; refine reaches_open_v1_tagged fun v1Rest hv1Rep => ?_
  rw [self_80_8 selfPtr] at hv1Rep ⊢; dsimp only [ChunkedKeysUnsampledPBOwn] at hv1Rep ⊢
  have hsp_r0 := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 = { r0 with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r0; dsimp at hsp_r0 hx20 hx27; subst hsp_r0 hx20 hx27; rfl]
  refine reaches_peek_optUcKeysUnsampled (selfPtr + 0x88#64) dq uc
    (by sep_frame; exact Entails.rfl) fun w19 _urest hw2 hw1 hurep => ?_
  sep_rw [stateVecCap_open_byte curBs hvf hfit1]; sym_steps; sym_branch hcap_eq
  · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
  · sym_steps; sep_rw [hurep]; sep_rw [stateVecCap_close_byte curBs 0x0a#8 hvf hfit1]
    cases uc with
    | none =>
      dsimp only [Option.isNone] at hw2; sym_branch hne2
      · exact absurd (by simpa using hw2) (by simpa using hne2)
      · have hraw_n : V1State.Chunked.KeysUnsampled.encodeRaw ⟨none⟩ = [] := rfl
        have hv0 : encodeVarint (BitVec.ofNat 64 0) = [0x00#8] := by decide
        rw [hraw_n, List.length_nil, hv0, List.length_singleton] at hfit_var
        have hx1_len : BitVec.ofNat 64 curBs.length + 1#64 = BitVec.ofNat 64 (curBs.length + 1) :=
          bv64_ofNat_add_one (by omega)
        conv => arg 3; arg 2; arg 1; simp only [hx1_len]
        have hopen_n := stateVecCap_open_byte (sp0 := rb.sp - 144#64) (curBs ++ [0x0a#8]) hvf hfit_var
        have hclose_n := stateVecCap_close_byte (sp0 := rb.sp - 144#64) (curBs ++ [0x0a#8]) 0x00#8 hvf hfit_var
        have hl1 : (curBs ++ [0x0a#8]).length = curBs.length + 1 := by simp
        rw [hl1] at hopen_n hclose_n hfit_var
        sep_rw [hopen_n]; sym_steps; sym_branch hcap_eq2
        · exact absurd (by simpa using hcap_eq2) (bv64_cap_ne_len (by omega) (by omega))
        · sym_steps to 0x710; sep_rw [hclose_n]
          have hout_n : (curBs ++ [0x0a#8]) ++ [0x00#8] = curBs ++ V1State.encodeRaw ⟨some (.keysUnsampled ⟨none⟩)⟩ := by
            change _ = curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 ⟨none⟩
            rw [hv1_eq, hraw_n, List.length_nil, hv0, List.append_nil, List.append_assoc]
          rw [hout_n]; apply reaches_front_to_3rd; apply reaches_to_frame
          refine ⟨_, hk _ (saved144_mk hs0.2) rfl, ?_⟩
          dsimp only [V1StatePBOwn]; rw [self_80_8 selfPtr]; dsimp only [ChunkedKeysUnsampledPBOwn]
          sep_rw [hv1Rep]; sep_perm
    | some u =>
      dsimp only [Option.isNone] at hw2; have hw1_u := hw1 u rfl
      sym_branch hne2
      · have hraw_u : V1State.Chunked.KeysUnsampled.encodeRaw ⟨some u⟩ =
            encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u := rfl
        rw [hraw_u] at hfit_var hfit_inner hv1_eq
        rw [List.length_append, List.length_singleton] at hfit_var
        have hout_u : ((curBs ++ [0x0a#8]) ++ encodeVarint
            (BitVec.ofNat 64 (encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u).length)) ++
            encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u =
            curBs ++ V1State.encodeRaw ⟨some (.keysUnsampled ⟨some u⟩)⟩ := by
          change _ = curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 ⟨some u⟩
          rw [hv1_eq]; simp [List.append_assoc]
        dsimp only [OptUnchunkedKeysUnsampledPBOwn]
        apply reaches_to_frame
        refine ⟨_, keys_unsampled_at_c60 env block selfPtr dq u (curBs ++ [0x0a#8]) _ _ (v1Rest ∗ Frame)
          hsp0_al hextra hvf hcap62 hw1_u (by rw [List.length_append, List.length_singleton]; exact hfit_var)
          hfit_inner hout_u (saved144_mk hs0.2) rfl rfl rfl (fun rEnd hsEnd hx27End => ?_), by sep_perm⟩
        apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
        dsimp only [V1StatePBOwn]; rw [self_80_8 selfPtr]
        dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]
        dsimp only [OptUnchunkedKeysUnsampledPBOwn] at hv1Rep; sep_rw [hv1Rep]; sep_perm
      · exact absurd (by simpa using hne2) (by simpa using hw2)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1ABase
