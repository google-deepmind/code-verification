/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` `V1State` Shared Helpers (`ProtoEncodeStateV1CBase`)

Provides shared buffer, `-1`-niche peek/unpeek, and `V1StatePBOwn` framing helpers for `V1State`
jump-table arms (`V1C`–`V1E`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_intro_left
)
open CryptoVerification.LibsignalSpqrV1 (
  ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn reaches_perm_from_2nd
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecCapFacts VecHdrFacts spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice
  VecBody spqrByteVecOwn_pack
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  SimdD8To15Eq SavedRegs144 savedRegs144_call cmn_one_cap_eq_false
  spqrByteVecCapOwn_open_byte spqrByteVecCapOwn_open_slice
  reaches_peek_byteVec reaches_peek_polyEncoder reaches_peek_polyDecoder
)

/-! ## 1. Shared Frame, Buffer, & `-1`-Niche Peek Helpers -/

theorem savedRegs144_upd {rb r r' : MachineRegs} (hs : SavedRegs144 rb r)
    (hsp : r'.sp = rb.sp - 144#64 := by rfl)
    (hsimd : SimdD8To15Eq r r' := by exact {}) :
    SavedRegs144 rb r' :=
  ⟨hsp, {
    d8_eq  := hsimd.d8_eq.trans hs.2.d8_eq
    d9_eq  := hsimd.d9_eq.trans hs.2.d9_eq
    d10_eq := hsimd.d10_eq.trans hs.2.d10_eq
    d11_eq := hsimd.d11_eq.trans hs.2.d11_eq
    d12_eq := hsimd.d12_eq.trans hs.2.d12_eq
    d13_eq := hsimd.d13_eq.trans hs.2.d13_eq
    d14_eq := hsimd.d14_eq.trans hs.2.d14_eq
    d15_eq := hsimd.d15_eq.trans hs.2.d15_eq }⟩

theorem savedRegs144_after {rb r rPre rbRet : MachineRegs}
    (hs : SavedRegs144 rb r) (hcs : CalleeSavedPreserved rPre rbRet)
    (hspPre : rPre.sp = rb.sp - 144#64 := by rfl)
    (hsimdPre : SimdD8To15Eq r rPre := by exact {}) :
    SavedRegs144 rb { rbRet with sp := rb.sp - 144#64 } :=
  savedRegs144_call (savedRegs144_upd hs hspPre hsimdPre) hcs hspPre.symm rfl

theorem reaches_to_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (k : ∃ Q_rest, Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post ∧ (rest ⊢ Q_rest)) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  let ⟨_, hh, hp⟩ := k; reaches_perm_from_2nd hh hp

theorem reaches_restore_head {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ (A ∗ Rest)) post) :
    Reaches onExit pc (A ∗ (ctx ∗ (regsOwn r ∗ Rest))) post :=
  Reaches.mono_pre (by sep_perm) h

theorem reaches_restore_head2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B ctx : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ (A ∗ B ∗ Rest)) post) :
    Reaches onExit pc (A ∗ B ∗ (ctx ∗ (regsOwn r ∗ Rest))) post :=
  Reaches.mono_pre (by sep_perm) h

theorem reaches_unpeek_at_head {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {P Whole Word Rest Tail : SepProp}
    {post : BitVec 64 → SepProp}
    (hrepack : (Word ∗ Rest) ⊢ Whole)
    (hextract : P ⊢ Word ∗ Rest ∗ Tail)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (Whole ∗ Tail)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ P) post := by
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r) hextract)) ?_
  refine Reaches.mono_pre ?_ hk
  exact sepConj_mono_right ctx (sepConj_mono_right (regsOwn r)
    (Entails.trans (by sep_perm : (Word ∗ Rest ∗ Tail) ⊢ (Word ∗ Rest) ∗ Tail)
      (sepConj_mono_left Tail hrepack)))

theorem reaches_open_exists_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {α : Sort _} {P Frame : SepProp} {F : α → SepProp} {post : BitVec 64 → SepProp}
    (hextract : P ⊢ (∃ₛ x : α, F x) ∗ Frame)
    (hk : ∀ x : α, Reaches onExit pc (F x ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  rw [Carbon.sepExists_sepConj_left]
  exact Reaches.exists_left hk

theorem reaches_rw_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {P LHS RHS Rest : SepProp} {post : BitVec 64 → SepProp}
    (hrw : LHS ⊢ RHS) (hextract : P ⊢ LHS ∗ Rest)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (RHS ∗ Rest)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ P) post :=
  Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r)
      (Entails.trans hextract (sepConj_mono_left Rest hrw))))
    hk

theorem reaches_open_pure_in_ctx (Q : Prop) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {P Rest : SepProp} {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ⌜Q⌝ ∗ Rest)
    (hk : Q → Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ P) post := by
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r) hextract)) ?_
  refine Reaches.mono_pre
    (by sep_perm : (ctx ∗ regsOwn r ∗ (⌜Q⌝ ∗ Rest)) ⊢ ⌜Q⌝ ∗ (ctx ∗ regsOwn r ∗ Rest)) ?_
  exact Reaches.pure_left hk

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

theorem bv64_cap_ne_len {used cap : Nat} (hlt : used < cap) (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 used) = false := by
  rw [Bool.eq_false_iff]; intro h
  have hnat := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

theorem uninit_len_toNat {dst : BitVec 64} {len cap : Nat}
    (hle : len ≤ cap) (h63 : cap < 2 ^ 63) :
    ptsToUninit dst len = ptsToUninit dst (BitVec.ofNat 64 len).toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem sp0_add_20 (sp0 : BitVec 64) : (sp0 + 0x18#64) + 8#64 = sp0 + 0x20#64 := by
  rw [BitVec.add_assoc]; rfl
theorem sp0_add_28 (sp0 : BitVec 64) : (sp0 + 0x18#64) + 16#64 = sp0 + 0x28#64 := by
  rw [BitVec.add_assoc]; rfl

theorem stateVecCap_open_byte {sp0 bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (hvf : VecCapFacts (sp0 + 0x18#64) bufPtr cap)
    (hle : curBs.length + 1 ≤ cap) :
    SpqrByteVecCapOwn (sp0 + 0x18#64) bufPtr cap curBs ⊢
      ptsToU64 (sp0 + 0x18#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sp0 + 0x20#64) .full bufPtr ∗
      ptsToU64 (sp0 + 0x28#64) .full (BitVec.ofNat 64 curBs.length) ∗
      ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) 1 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1)) := by
  have h := spqrByteVecCapOwn_open_byte curBs hvf hle
  rwa [sp0_add_20 sp0, sp0_add_28 sp0] at h

theorem stateVecCap_close_byte {sp0 bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvf : VecCapFacts (sp0 + 0x18#64) bufPtr cap) (hle : curBs.length + 1 ≤ cap) :
    (ptsToU64 (sp0 + 0x18#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sp0 + 0x20#64) .full bufPtr ∗
      ptsToU64 (sp0 + 0x28#64) .full (BitVec.ofNat 64 curBs.length + 1#64) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full [b] ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
      SpqrByteVecCapOwn (sp0 + 0x18#64) bufPtr cap (curBs ++ [b]) := by
  have h := spqrByteVecCapOwn_close_byte curBs b hvf hle
  rwa [sp0_add_20 sp0, sp0_add_28 sp0] at h

theorem stateVecCap_open_slice {sp0 bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (n : Nat) (hvf : VecCapFacts (sp0 + 0x18#64) bufPtr cap)
    (hle : curBs.length + n ≤ cap) (hpos : 0 < cap) :
    SpqrByteVecCapOwn (sp0 + 0x18#64) bufPtr cap curBs ⊢
      ptsToU64 (sp0 + 0x18#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sp0 + 0x20#64) .full bufPtr ∗
      ptsToU64 (sp0 + 0x28#64) .full (BitVec.ofNat 64 curBs.length) ∗
      ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) n ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + n)) (cap - (curBs.length + n)) := by
  have h := spqrByteVecCapOwn_open_slice curBs n hvf hle hpos
  rwa [sp0_add_20 sp0, sp0_add_28 sp0] at h

theorem stateVecCap_close_slice {sp0 bufPtr : BitVec 64} {cap : Nat}
    (curBs fbs : List (BitVec 8)) (hpos : 0 < cap)
    (hvf : VecCapFacts (sp0 + 0x18#64) bufPtr cap) (hle : curBs.length + fbs.length ≤ cap) :
    (ptsToU64 (sp0 + 0x18#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sp0 + 0x20#64) .full bufPtr ∗
      ptsToU64 (sp0 + 0x28#64) .full (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full fbs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + fbs.length))
        (cap - (curBs.length + fbs.length))) ⊢
      SpqrByteVecCapOwn (sp0 + 0x18#64) bufPtr cap (curBs ++ fbs) := by
  have h := spqrByteVecCapOwn_close_slice curBs fbs hpos hvf hle
  rwa [sp0_add_20 sp0, sp0_add_28 sp0] at h

theorem reaches_open_byteVec_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {P Rest : SepProp}
    {block : BitVec 64 → Nat → SepProp} (p0 p8 p16 : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hp8 : p0 + 8#64 = p8) (hp16 : p0 + 16#64 = p16)
    (hextract : P ⊢ SpqrByteVecOwn block p0 dq bs ∗ Rest)
    (hk : ∀ (vCap : Nat) (vBuf : BitVec 64),
      VecHdrFacts p0 vBuf vCap bs →
      Reaches onExit pc (ctx ∗ regsOwn r ∗
        (ptsToU64 p0 dq (BitVec.ofNat 64 vCap) ∗
          ptsToU64 p8 dq vBuf ∗
          ptsToU64 p16 dq (BitVec.ofNat 64 bs.length) ∗
          VecBody block vBuf dq vCap bs ∗ Rest)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ P) post := by
  subst hp8 hp16
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r) hextract)) ?_
  dsimp only [SpqrByteVecOwn]
  refine reaches_open_exists_any (by sep_frame; exact Entails.rfl) fun vCap => ?_
  apply reaches_restore_head
  refine reaches_open_exists_any (by sep_frame; exact Entails.rfl) fun vBuf => ?_
  rw [Carbon.sepConj_assoc]
  refine Reaches.pure_left fun hpure => ?_
  exact Reaches.mono_pre (by dsimp only [VecBody]; sep_perm) (hk vCap vBuf hpure)

theorem byteVec_pack_at (block : BitVec 64 → Nat → SepProp) (p0 p8 p16 vBuf : BitVec 64)
    (dq : Dfrac) (vCap : Nat) (bs : List (BitVec 8))
    (hp8 : p0 + 8#64 = p8) (hp16 : p0 + 16#64 = p16)
    (hf : VecHdrFacts p0 vBuf vCap bs) :
    (ptsToU64 p0 dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 p8 dq vBuf ∗
      ptsToU64 p16 dq (BitVec.ofNat 64 bs.length) ∗ VecBody block vBuf dq vCap bs) ⊢
      SpqrByteVecOwn block p0 dq bs := by
  subst hp8 hp16
  exact spqrByteVecOwn_pack block p0 vBuf dq vCap bs hf

theorem reaches_peek_niche_none {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Frame : SepProp} {P : List (BitVec 8) → Prop} (p nw : BitVec 64) (dq : Dfrac)
    {post : BitVec 64 → SepProp}
    (hk : ∀ rest : SepProp,
      ((ptsToU64 p dq nw ∗ rest) ⊢ (∃ₛ t, ⌜P t⌝ ∗ ptsToU64 p dq nw ∗ ptsTo (p + 8#64) dq t)) →
      Reaches onExit pc (ptsToU64 p dq nw ∗ rest ∗ Frame) post) :
    Reaches onExit pc ((∃ₛ t, ⌜P t⌝ ∗ ptsToU64 p dq nw ∗ ptsTo (p + 8#64) dq t) ∗ Frame) post := by
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
  have hrep : (ptsToU64 p dq nw ∗ ptsTo (p + 8#64) dq tail) ⊢
      (∃ₛ t, ⌜P t⌝ ∗ ptsToU64 p dq nw ∗ ptsTo (p + 8#64) dq t) := by
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left hp Entails.rfl
  exact Reaches.mono_pre (by sep_perm) (hk _ hrep)

theorem reaches_peek_optAuth_cmn1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option ProtoAuthenticator) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptProtoAuthenticatorOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none => exact reaches_peek_niche_none p vecNoneNicheWord dq fun r hr => hk _ r (by decide) hr
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; rw [Carbon.sepConj_assoc]
    refine Reaches.pure_left fun hp => reaches_peek_byteVec p dq a.rootKey (by sep_frame; exact Entails.rfl)
      fun cap vrest hcap hvrep => ?_
    let rest : SepProp := vrest ∗ SpqrByteVecOwn block (p + 24#64) dq a.macKey
    have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq (some a) := by
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, rest]
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _)
        (sepConj_mono_left _ hvrep)
    exact Reaches.mono_pre (by dsimp only [rest]; sep_perm) (hk _ rest (cmn_one_cap_eq_false hcap) hrep)

theorem reaches_peek_optPolyEnc_cmn1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialEncoder) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptPolyEncoderPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptPolyEncoderPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none => exact reaches_peek_niche_none p vecNoneNicheWord dq fun r hr => hk _ r (by decide) hr
  | some pb =>
    exact reaches_peek_polyEncoder p dq pb Entails.rfl
      fun _ rest hcap hrep => hk _ rest (cmn_one_cap_eq_false hcap) hrep

theorem reaches_peek_optPolyDec_cmn1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialDecoder) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptPolyDecoderPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptPolyDecoderPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none => exact reaches_peek_niche_none p vecNoneNicheWord dq fun r hr => hk _ r (by decide) hr
  | some pb =>
    exact reaches_peek_polyDecoder p dq pb Entails.rfl
      fun _ rest hcap hrep => hk _ rest (cmn_one_cap_eq_false hcap) hrep

theorem reaches_peek_optUcHeaderRecv_cmn1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderReceived)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptUnchunkedHeaderReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedHeaderReceivedPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none => exact reaches_peek_niche_none p vecNoneNicheWord dq fun r hr => hk _ r (by decide) hr
  | some u =>
    dsimp only [OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]; rw [Carbon.sepConj_assoc]
    refine Reaches.pure_left fun hp => reaches_peek_byteVec p dq u.hdr (by sep_frame; exact Entails.rfl)
      fun cap vrest hcap hvrep => ?_
    let rest : SepProp := vrest ∗ OptProtoAuthenticatorOwn block (p + 0x18#64) dq u.auth ∗
      ptsToU64 (p + 0x48#64) dq u.epoch
    have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢
        OptUnchunkedHeaderReceivedPBOwn block p dq (some u) := by
      dsimp only [OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn, rest]
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _)
        (sepConj_mono_left _ hvrep)
    exact Reaches.mono_pre (by dsimp only [rest]; sep_perm) (hk _ rest (cmn_one_cap_eq_false hcap) hrep)

theorem reaches_peek_optUcHeaderSent_cmn1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderSent)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptUnchunkedHeaderSentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedHeaderSentPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none => exact reaches_peek_niche_none p vecNoneNicheWord dq fun r hr => hk _ r (by decide) hr
  | some u =>
    dsimp only [OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn]; rw [Carbon.sepConj_assoc]
    refine Reaches.pure_left fun hp => reaches_peek_byteVec p dq u.ek (by sep_frame; exact Entails.rfl)
      fun cap vrest hcap hvrep => ?_
    let rest : SepProp := vrest ∗ SpqrByteVecOwn block (p + 0x18#64) dq u.dk ∗
      OptProtoAuthenticatorOwn block (p + 0x30#64) dq u.auth ∗ ptsToU64 (p + 0x60#64) dq u.epoch
    have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢
        OptUnchunkedHeaderSentPBOwn block p dq (some u) := by
      dsimp only [OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn, rest]
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _)
        (sepConj_mono_left _ hvrep)
    exact Reaches.mono_pre (by dsimp only [rest]; sep_perm) (hk _ rest (cmn_one_cap_eq_false hcap) hrep)

theorem reaches_peek_optUcCt1SentEkRecv_cmn1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1SentEkReceived)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptUnchunkedCt1SentEkReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt1SentEkReceivedPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none => exact reaches_peek_niche_none p vecNoneNicheWord dq fun r hr => hk _ r (by decide) hr
  | some u =>
    dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn]; rw [Carbon.sepConj_assoc]
    refine Reaches.pure_left fun hp => reaches_peek_byteVec p dq u.es (by sep_frame; exact Entails.rfl)
      fun cap vrest hcap hvrep => ?_
    let rest : SepProp := vrest ∗ SpqrByteVecOwn block (p + 0x18#64) dq u.ek ∗
      SpqrByteVecOwn block (p + 0x30#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (p + 0x48#64) dq u.auth ∗ ptsToU64 (p + 0x78#64) dq u.epoch
    have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢
        OptUnchunkedCt1SentEkReceivedPBOwn block p dq (some u) := by
      dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn, rest]
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _)
        (sepConj_mono_left _ hvrep)
    exact Reaches.mono_pre (by dsimp only [rest]; sep_perm) (hk _ rest (cmn_one_cap_eq_false hcap) hrep)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase
