/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePoly
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode2

/-! # SPQR State Encoding Part 3: `V1State` Tails & 5 `InnerState` Arms (`Cli.SpqrSendStateEncode3`)
Proves the shared `encSub283cAtom` tails (`0x2874`, `0x2bcc`, `0x2de8`), generic option-peek combinators, and 5 of
the 11 `V1State.InnerState` arms (`ekSentCt1Received`, `ct1Acknowledged`, `ct1Received`, `noHeaderReceived`,
`ct2Sampled`) in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateEncode3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent Dfrac Entails ptsTo ptsToU64 StackBelow regsOwn Reaches
  sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State PolynomialEncoder PolynomialDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeKey encodeUint64Field encodeMessage encodeOptMessage)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen varintLen_bounds)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx spqrSendCoinsAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn ProtoAuthenticatorOwn reaches_pull_pure_4 reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (nicheMinus2Word OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn
  ChunkedNoHeaderReceivedPBOwn ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30 encodeOptMessage_length)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs (ubfm_lsr6 hw_clz_lsr6_eq_varintLen ofNat_add_comm_eq msg_wrap_eq
  cmn_one_ofNat_false adds_ofNat_hs_false msg_wrap_ls_false msg_wrap_hi_false reaches_peek_byteVec reaches_peek_polyEncoder reaches_peek_polyDecoder)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf (enc_len_poly_encoder_ok enc_len_poly_decoder_ok
  enc_len_uc_no_header_recv_ok enc_len_uc_ct2_sent_ok enc_len_uc_ek_sent_ct1_recv_ok enc_len_uc_ct1_sent_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  bv64_cap_ne_len encodeVarint_len_pos uninit_split_at ratchet_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (VecCapFacts prostMsgEncodeFixedTagCapSpec_frameX16
  prostMsgEncodeFixedTagCapSpec_frameX30 prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30 spqrByteVecCapOwn_close_byte)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (msg_enc_authenticator_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePoly (msg_enc_poly_encoder_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec (msg_enc_poly_decoder_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc (encodeUint64Field_zero msg_enc_ek_sent_ct1_received_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode (msg_enc_ct1_sent_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers
  liftAtomOk reaches_with_subAtom exit_subAtom encSub1e6cAtom encSub1e6cAtom_ok encSub2434Atom encSub2434Atom_ok encSub283cAtom encSub283cAtom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase (EncodeSavedRegs encodeSavedRegs_step ctx_spqr_send_code)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode1 (V1Word0Tag)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode2 (SimdLowEq simdCalleeSaved_of_lowEq
  encodeSavedRegs_post_call encodeSavedRegs_post_call2 encodeSavedRegs_post_call3
  mov_strb_byte encodeUint64Field_ne encodeMessage_pos)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (simdCalleeSaved_of_call)

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000
attribute [local simp] prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30 prostEncodeVarintCapSpec_frameX16
  prostEncodeVarintCapSpec_frameX30 prostMsgEncodeFixedTagCapSpec_frameX16 prostMsgEncodeFixedTagCapSpec_frameX30
  prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30

/-! ## 1. Arm Contract, `V1Word0Tag` Helpers, & Option Peek Combinators -/

@[expose] def V1ArmEncodeOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) (block : BitVec 64 → Nat → SepProp)
    (rb0 rb rArm : MachineRegs) (sretPtr bufPtr : BitVec 64) (cap calleeStack : Nat)
    (startOff : BitVec 64) (is : V1State.InnerState) (bsHdr : List (BitVec 8)) (frame : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  let sp := rb0.sp - 0x1f80#64
  (∀ rEnd : MachineRegs, EncodeSavedRegs rb0 rb rEnd sretPtr → rEnd.x25 = rb.x25 →
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x184c#64)
      (ctx ∗ regsOwn rEnd ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsHdr ++ V1State.InnerState.encode is) ∗
        V1StatePBOwn block (sp + 0x12e0#64) .full ⟨some is⟩ ∗ frame) post) →
  Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + startOff)
    (ctx ∗ regsOwn rArm ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
      SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsHdr ∗ V1StatePBOwn block (sp + 0x12e0#64) .full ⟨some is⟩ ∗ frame) post

private theorem encodeSavedRegs_post_call4 {rb0 rbEntry rBase rP1 rR1 rP2 rR2 rP3 rR3 rP4 rR4 r2 : MachineRegs} {sretPtr : BitVec 64}
    (hs : EncodeSavedRegs rb0 rbEntry rBase sretPtr) (hcs1 : CalleeSavedPreserved rP1 rR1) (hcs2 : CalleeSavedPreserved rP2 rR2)
    (hcs3 : CalleeSavedPreserved rP3 rR3) (hcs4 : CalleeSavedPreserved rP4 rR4) (hsp : r2.sp = rb0.sp - 0x1f80#64 := by rfl)
    (hx19 : r2.x19 = rBase.x19 := by rfl) (hx21 : r2.x21 = rBase.x21 := by rfl) (hx23 : r2.x23 = rBase.x23 := by rfl)
    (hx28 : r2.x28 = rBase.x28 := by rfl) (hx29 : r2.x29 = rBase.x29 := by rfl)
    (hp1 : SimdLowEq rP1 rBase := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (hp2 : SimdLowEq rP2 rR1 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hp3 : SimdLowEq rP3 rR2 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (hp4 : SimdLowEq rP4 rR3 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hr4 : SimdLowEq r2 rR4 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) : EncodeSavedRegs rb0 rbEntry r2 sretPtr := by
  exact ⟨hsp, hx19.trans hs.2.1, hx21.trans hs.2.2.1, hx23.trans hs.2.2.2.1, hx28.trans hs.2.2.2.2.1, hx29.trans hs.2.2.2.2.2.1,
    simdCalleeSaved_of_lowEq (simdCalleeSaved_of_call (simdCalleeSaved_of_lowEq (simdCalleeSaved_of_call (simdCalleeSaved_of_lowEq
      (simdCalleeSaved_of_call (simdCalleeSaved_of_lowEq (simdCalleeSaved_of_call (simdCalleeSaved_of_lowEq hs.2.2.2.2.2.2 hp1) hcs1) hp2) hcs2) hp3) hcs3) hp4) hcs4) hr4⟩

theorem v1Word0Tag_ct1Sampled_uc_iff {v : V1State.Chunked.Ct1Sampled} {w : BitVec 64}
    (htag : V1Word0Tag ⟨some (.ct1Sampled v)⟩ w) : (w + 1#64 == 0#64) = true ↔ v.uc = none := by
  unfold V1Word0Tag at htag; dsimp only at htag; cases huc : v.uc <;> simp only [huc] at htag
  · subst htag; simp [vecNoneNicheWord]
  · rcases htag with ⟨cap, hcap63, rfl⟩; simp only [reduceCtorEq, iff_false]; exact cmn_one_ofNat_false hcap63

theorem reaches_extract_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {φ : Prop}
    {post : BitVec 64 → SepProp} (hperm : P ⊢ ⌜φ⌝ ∗ Frame) (hk : φ → Reaches onExit pc Frame post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.pure_left hk)

theorem reaches_peek_optPolyDec_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialDecoder) {post : BitVec 64 → SepProp} (hperm : P ⊢ OptPolyDecoderPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptPolyDecoderPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none =>
    dsimp only [OptPolyDecoderPBOwn]; rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun tail => Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + 0x28 ≤ 2 ^ 64 ∧ tail.length = 32⌝ ∗ (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => hk vecNoneNicheWord _ (by simp [vecNoneNicheWord])
        (by dsimp only [OptPolyDecoderPBOwn]; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hbd (by sep_perm)))
  | some pd =>
    dsimp only [OptPolyDecoderPBOwn]; exact reaches_peek_polyDecoder p dq pd Entails.rfl fun cap rest hcap hrep =>
      hk (BitVec.ofNat 64 cap) rest (by simp only [reduceCtorEq, iff_false]; exact cmn_one_ofNat_false hcap) hrep

theorem reaches_peek_optPolyEnc_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialEncoder) {post : BitVec 64 → SepProp} (hperm : P ⊢ OptPolyEncoderPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptPolyEncoderPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none =>
    dsimp only [OptPolyEncoderPBOwn]; rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun tail => Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗ (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => hk vecNoneNicheWord _ (by simp [vecNoneNicheWord])
        (by dsimp only [OptPolyEncoderPBOwn]; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hbd (by sep_perm)))
  | some pe =>
    dsimp only [OptPolyEncoderPBOwn]; exact reaches_peek_polyEncoder p dq pe Entails.rfl fun cap rest hcap hrep =>
      hk (BitVec.ofNat 64 cap) rest (by simp only [reduceCtorEq, iff_false]; exact cmn_one_ofNat_false hcap) hrep

theorem reaches_peek_optPolyDec_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C Regs R Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialDecoder) {post : BitVec 64 → SepProp} (hperm : R ⊢ OptPolyDecoderPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptPolyDecoderPBOwn block p dq opt) →
      Reaches onExit pc (C ∗ Regs ∗ ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc (C ∗ Regs ∗ R) post :=
  reaches_peek_optPolyDec_word0 (Frame := C ∗ Regs ∗ Frame) p dq opt (Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs hperm)) (by sep_perm))
    fun w rest hiff hrep => Reaches.mono_pre (by sep_perm) (hk w rest hiff hrep)

theorem reaches_peek_optPolyEnc_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C Regs R Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialEncoder) {post : BitVec 64 → SepProp} (hperm : R ⊢ OptPolyEncoderPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptPolyEncoderPBOwn block p dq opt) →
      Reaches onExit pc (C ∗ Regs ∗ ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc (C ∗ Regs ∗ R) post :=
  reaches_peek_optPolyEnc_word0 (Frame := C ∗ Regs ∗ Frame) p dq opt (Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs hperm)) (by sep_perm))
    fun w rest hiff hrep => Reaches.mono_pre (by sep_perm) (hk w rest hiff hrep)

theorem reaches_peek_optAuth_both {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option ProtoAuthenticator) {post : BitVec 64 → SepProp} (hperm : P ⊢ OptProtoAuthenticatorOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, (w + 2#64 == 0#64) = false → ((w + 1#64 == 0#64) = true ↔ opt = none) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq opt) → Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn]; rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun tail => Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + 0x30 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗ (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => hk vecNoneNicheWord _ (by decide) (by simp [vecNoneNicheWord])
        (by dsimp only [OptProtoAuthenticatorOwn]; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hbd (by sep_perm)))
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
    refine Reaches.mono_pre (show _ ⊢ ⌜p.toNat + 48 ≤ 2 ^ 64⌝ ∗ (SpqrByteVecOwn block p dq a.rootKey ∗ SpqrByteVecOwn block (p + 24#64) dq a.macKey ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => reaches_peek_byteVec p dq a.rootKey (by sep_frame; exact Entails.rfl)
        fun cap restVec hcap63 hrepackVec => Reaches.mono_pre (by sep_perm) (hk (BitVec.ofNat 64 cap) (restVec ∗ SpqrByteVecOwn block (p + 24#64) dq a.macKey)
          (by rw [Bool.eq_false_iff]; intro heq; have hnat := congrArg BitVec.toNat (eq_of_beq heq); simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; omega)
          (by simp only [reduceCtorEq, iff_false]; exact cmn_one_ofNat_false hcap63) ?_))
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; refine pure_sepConj_intro_left hbd ?_; sep_rw [hrepackVec]; sep_perm

theorem reaches_peek_optAuth_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C Regs R Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option ProtoAuthenticator) {post : BitVec 64 → SepProp} (hperm : R ⊢ OptProtoAuthenticatorOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, (w + 2#64 == 0#64) = false → ((w + 1#64 == 0#64) = true ↔ opt = none) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq opt) → Reaches onExit pc (C ∗ Regs ∗ ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc (C ∗ Regs ∗ R) post :=
  reaches_peek_optAuth_both (Frame := C ∗ Regs ∗ Frame) p dq opt (Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs hperm)) (by sep_perm))
    fun w rest hw2 hw1 hrep => Reaches.mono_pre (by sep_perm) (hk w rest hw2 hw1 hrep)

theorem reaches_peek_niche1_vec0 {U : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (OptOwn : Option U → SepProp) (sz tailLen : Nat) (vec0 : U → List (BitVec 8)) (restOwn : U → SepProp) (p : BitVec 64) (dq : Dfrac) (opt : Option U)
    {post : BitVec 64 → SepProp} (hperm : P ⊢ OptOwn opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptOwn opt) → Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post)
    (hnone : OptOwn none = ∃ₛ tail : List (BitVec 8), ⌜p.toNat + sz ≤ 2 ^ 64 ∧ tail.length = tailLen⌝ ∗ ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail := by rfl)
    (hsome : ∀ u, OptOwn (some u) = (⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn block p dq (vec0 u) ∗ restOwn u) := by intro _; rfl) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none =>
    rw [hnone, sepExists_sepConj_left]
    refine Reaches.exists_left fun tail => Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + sz ≤ 2 ^ 64 ∧ tail.length = tailLen⌝ ∗ (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => hk vecNoneNicheWord _ (by simp [vecNoneNicheWord]) (by rw [hnone]; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hbd (by sep_perm)))
  | some u =>
    rw [hsome u]
    refine Reaches.mono_pre (show _ ⊢ ⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗ (SpqrByteVecOwn block p dq (vec0 u) ∗ restOwn u ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => reaches_peek_byteVec p dq (vec0 u) (by sep_frame; exact Entails.rfl)
        fun cap restVec hcap63 hrepackVec => Reaches.mono_pre (by sep_perm) (hk (BitVec.ofNat 64 cap) (restVec ∗ restOwn u)
          (by simp only [reduceCtorEq, iff_false]; exact cmn_one_ofNat_false hcap63) (by rw [hsome u]; refine pure_sepConj_intro_left hbd ?_; sep_rw [hrepackVec]; sep_perm)))

theorem reaches_peek_niche2_auth0 {U : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (OptOwn : Option U → SepProp) (authFn : U → Option ProtoAuthenticator) (epFn : U → BitVec 64) (p : BitVec 64) (dq : Dfrac) (opt : Option U)
    {post : BitVec 64 → SepProp} (hperm : P ⊢ OptOwn opt ∗ Frame)
    (hk : ∀ w rest, ((w + 2#64 == 0#64) = true ↔ opt = none) → (∀ u, opt = some u → ((w + 1#64 == 0#64) = true ↔ authFn u = none)) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptOwn opt) → Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post)
    (hnone : OptOwn none = ∃ₛ tail : List (BitVec 8), ⌜p.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗ ptsToU64 p dq nicheMinus2Word ∗ ptsTo (p + 8#64) dq tail := by rfl)
    (hsome : ∀ u, OptOwn (some u) = (⌜p.toNat + 0x38 ≤ 2 ^ 64⌝ ∗ OptProtoAuthenticatorOwn block p dq (authFn u) ∗ ptsToU64 (p + 0x30#64) dq (epFn u)) := by intro _; rfl) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none =>
    rw [hnone, sepExists_sepConj_left]
    refine Reaches.exists_left fun tail => Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗ (ptsToU64 p dq nicheMinus2Word ∗ ptsTo (p + 8#64) dq tail ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => hk nicheMinus2Word _ (by simp [nicheMinus2Word]) (by intro _ h; cases h)
        (by rw [hnone]; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hbd (by sep_perm)))
  | some u =>
    rw [hsome u]
    refine Reaches.mono_pre (show _ ⊢ ⌜p.toNat + 0x38 ≤ 2 ^ 64⌝ ∗ (OptProtoAuthenticatorOwn block p dq (authFn u) ∗ ptsToU64 (p + 0x30#64) dq (epFn u) ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => reaches_peek_optAuth_both p dq (authFn u) (by sep_frame; exact Entails.rfl)
        fun w restA hw2 hw1 hrepA => Reaches.mono_pre (by sep_perm) (hk w (restA ∗ ptsToU64 (p + 0x30#64) dq (epFn u)) (by simp [hw2]) (fun _ hu' => by cases hu'; exact hw1)
          (by rw [hsome u]; refine pure_sepConj_intro_left hbd ?_; sep_rw [hrepA]; sep_perm)))

private theorem reaches_peek_optUcEkCt1_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.EkSentCt1Received) {post : BitVec 64 → SepProp} (hperm : P ⊢ OptUnchunkedEkSentCt1ReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedEkSentCt1ReceivedPBOwn block p dq opt) → Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post :=
  reaches_peek_niche1_vec0 (OptUnchunkedEkSentCt1ReceivedPBOwn block p dq) 0x68 96 (fun u => u.dk)
    (fun u => SpqrByteVecOwn block (p + 0x18#64) dq u.ct1 ∗ OptProtoAuthenticatorOwn block (p + 0x30#64) dq u.auth ∗ ptsToU64 (p + 0x60#64) dq u.epoch) p dq opt hperm hk
private theorem reaches_peek_optUcCt1Sent_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1Sent) {post : BitVec 64 → SepProp} (hperm : P ⊢ OptUnchunkedCt1SentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt1SentPBOwn block p dq opt) → Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post :=
  reaches_peek_niche1_vec0 (OptUnchunkedCt1SentPBOwn block p dq) 0x80 120 (fun u => u.hdr)
    (fun u => SpqrByteVecOwn block (p + 0x18#64) dq u.es ∗ SpqrByteVecOwn block (p + 0x30#64) dq u.ct1 ∗ OptProtoAuthenticatorOwn block (p + 0x48#64) dq u.auth ∗ ptsToU64 (p + 0x78#64) dq u.epoch) p dq opt hperm hk
private theorem reaches_peek_optUcNoHdr_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.NoHeaderReceived) {post : BitVec 64 → SepProp} (hperm : P ⊢ OptUnchunkedNoHeaderReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 2#64 == 0#64) = true ↔ opt = none) → (∀ u, opt = some u → ((w + 1#64 == 0#64) = true ↔ u.auth = none)) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedNoHeaderReceivedPBOwn block p dq opt) → Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post :=
  reaches_peek_niche2_auth0 (block := block) (OptUnchunkedNoHeaderReceivedPBOwn block p dq) (fun u => u.auth) (fun u => u.epoch) p dq opt hperm hk
private theorem reaches_peek_optUcCt2Sent_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct2Sent) {post : BitVec 64 → SepProp} (hperm : P ⊢ OptUnchunkedCt2SentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 2#64 == 0#64) = true ↔ opt = none) → (∀ u, opt = some u → ((w + 1#64 == 0#64) = true ↔ u.auth = none)) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt2SentPBOwn block p dq opt) → Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post :=
  reaches_peek_niche2_auth0 (block := block) (OptUnchunkedCt2SentPBOwn block p dq) (fun u => u.auth) (fun u => u.epoch) p dq opt hperm hk

/-! ## 2. Shared `encSub283cAtom` Tails (`0x2874`, `0x2bcc`, `0x2de8` -> `0x184c`) -/

set_option hygiene false in
local macro "prove_tail_polyDec_283c" tagExpr:term "," locStart:num "," locCall:num : term => `(by
  intro sp; have hcode := ctx_spqr_send_code hctx
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have _hsp_al : sp.toNat % 16 = 0 := by omega
  refine reaches_with_subAtom encSub283cAtom 0x283c $locStart hcode encSub283cAtom_ok rfl ?_
  intro plSub ctxSub _hsub; have _ : SepPersistent ctxSub := inferInstance
  have hno_ven : ∀ id off, plSub.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  have _hv := hno_ven encSub283cAtom.id $locCall
  have hsp : rCur.sp = sp := hs.1; have hr0 : rCur = { rCur with sp := sp, x1 := msgPtr, x25 := rb.x25 } := by cases rCur; subst hsp hx1 hx25; rfl
  (conv in regsOwn rCur => rw [hr0]); sym_steps to $locCall
  sym_call (liftAtomOk encSub283cAtom 0x283c
    (msg_enc_poly_decoder_cap_atom_ok block $tagExpr msgPtr (sp + 0x590#64) bufPtr .full pd cap curBs hpl hctx (enc_len_poly_decoder_ok block msgPtr .full pd hctx)))
  sym_steps 1
  refine exit_subAtom 0x184c#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]) ?_
  exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_post_call hs hcs) rfl) (by sep_perm))

theorem step_tail_polyDec3_2874 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rCur : MachineRegs} {sretPtr bufPtr msgPtr : BitVec 64} {cap calleeStack : Nat} (pd : PolynomialDecoder) (curBs : List (BitVec 8)) (frame : SepProp)
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rCur sretPtr)
    (hx1 : rCur.x1 = msgPtr) (hx25 : rCur.x25 = rb.x25) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : 176 ≤ calleeStack)
    (hfit : curBs.length + (encodeMessage PolynomialDecoder.encodeRaw 3#32 pd).length ≤ cap)
    (hk : ∀ rEnd : MachineRegs, EncodeSavedRegs rb0 rb rEnd sretPtr → rEnd.x25 = rb.x25 →
      let sp := rb0.sp - 0x1f80#64
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x184c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow sp calleeStack ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (curBs ++ encodeMessage PolynomialDecoder.encodeRaw 3#32 pd) ∗
          PolynomialDecoderPBOwn block msgPtr .full pd ∗ frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x2874#64)
      (ctx ∗ regsOwn rCur ∗ StackBelow sp calleeStack ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap curBs ∗ PolynomialDecoderPBOwn block msgPtr .full pd ∗ frame) post :=
  prove_tail_polyDec_283c 3#32, 0x038, 0x040

theorem step_tail_polyDec2_2bcc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rCur : MachineRegs} {sretPtr bufPtr msgPtr : BitVec 64} {cap calleeStack : Nat} (pd : PolynomialDecoder) (curBs : List (BitVec 8)) (frame : SepProp)
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rCur sretPtr)
    (hx1 : rCur.x1 = msgPtr) (hx25 : rCur.x25 = rb.x25) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : 176 ≤ calleeStack)
    (hfit : curBs.length + (encodeMessage PolynomialDecoder.encodeRaw 2#32 pd).length ≤ cap)
    (hk : ∀ rEnd : MachineRegs, EncodeSavedRegs rb0 rb rEnd sretPtr → rEnd.x25 = rb.x25 →
      let sp := rb0.sp - 0x1f80#64
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x184c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow sp calleeStack ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (curBs ++ encodeMessage PolynomialDecoder.encodeRaw 2#32 pd) ∗
          PolynomialDecoderPBOwn block msgPtr .full pd ∗ frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x2bcc#64)
      (ctx ∗ regsOwn rCur ∗ StackBelow sp calleeStack ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap curBs ∗ PolynomialDecoderPBOwn block msgPtr .full pd ∗ frame) post :=
  prove_tail_polyDec_283c 2#32, 0x390, 0x398

theorem step_tail_polyEnc_2de8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rCur : MachineRegs} {sretPtr bufPtr msgPtr : BitVec 64} {cap calleeStack : Nat} (pe : PolynomialEncoder) (curBs : List (BitVec 8)) (frame : SepProp)
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rCur sretPtr)
    (hx0 : rCur.x0 = msgPtr) (hx25 : rCur.x25 = rb.x25) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : 176 ≤ calleeStack)
    (hfit : curBs.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pe).length ≤ cap)
    (hk : ∀ rEnd : MachineRegs, EncodeSavedRegs rb0 rb rEnd sretPtr → rEnd.x25 = rb.x25 →
      let sp := rb0.sp - 0x1f80#64
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x184c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow sp calleeStack ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (curBs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pe) ∗
          PolynomialEncoderPBOwn block msgPtr .full pe ∗ frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x2de8#64)
      (ctx ∗ regsOwn rCur ∗ StackBelow sp calleeStack ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap curBs ∗ PolynomialEncoderPBOwn block msgPtr .full pe ∗ frame) post := by
  intro sp; have hcode := ctx_spqr_send_code hctx
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have _hsp_al : sp.toNat % 16 = 0 := by omega
  refine reaches_with_subAtom encSub283cAtom 0x283c 0x5ac hcode encSub283cAtom_ok rfl ?_
  intro plSub ctxSub _hsub; have _ : SepPersistent ctxSub := inferInstance
  have hno_ven : ∀ id off, plSub.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers; have _hv5b0 := hno_ven encSub283cAtom.id 0x5b0
  have hsp : rCur.sp = sp := hs.1; have hr0 : rCur = { rCur with sp := sp, x0 := msgPtr, x25 := rb.x25 } := by cases rCur; subst hsp hx0 hx25; rfl
  (conv in regsOwn rCur => rw [hr0]); sym_steps to 0x5b0
  sym_call (liftAtomOk encSub283cAtom 0x283c
    (msg_enc_poly_encoder_cap_atom_ok block msgPtr (sp + 0x590#64) bufPtr .full pe cap curBs hpl hctx (enc_len_poly_encoder_ok block msgPtr .full pe hctx)))
  sym_steps 1
  refine exit_subAtom 0x184c#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]) ?_
  exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_post_call hs hcs) rfl) (by sep_perm)

/-! ## 3. Template A: 3 Callee-Encoded 2-Field Arms (`ekSentCt1Received`, `ct1Acknowledged`, `ct1Received`) -/

set_option hygiene false in
local macro "v1_2field_open" innerCtor:ident "," outerTag:term "," tagByte:term "," discWord:term ","
    ChOwn:ident "," ChEncRaw:ident "," tailSpOff:term "," tailByteLen:num "," chSize:term ","
    ucEncRaw:ident "," f2EncRaw:ident "," f2Tag:term "," fieldConj:term : tactic => `(tactic| (
  unfold V1ArmEncodeOk; intro sp hk; have hcode := ctx_spqr_send_code hctx
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have _hsp_al : sp.toNat % 16 = 0 := by omega
  rcases v with ⟨uc, f2⟩
  let f1Len := (encodeOptMessage $ucEncRaw 1#32 uc).length; let f2Len := (encodeOptMessage $f2EncRaw $f2Tag f2).length; let innerLen := f1Len + f2Len
  have hch_eq : V1State.InnerState.encode ($innerCtor ⟨uc, f2⟩) =
      [$tagByte] ++ (encodeVarint (BitVec.ofNat 64 innerLen) ++ (encodeOptMessage $ucEncRaw 1#32 uc ++ encodeOptMessage $f2EncRaw $f2Tag f2)) := by
    have hkT : encodeKey $outerTag .lengthDelimited = [$tagByte] := rfl
    have hraw_len : ($ChEncRaw ⟨uc, f2⟩).length = innerLen := by unfold $ChEncRaw; simp only [List.length_append]; rfl
    unfold V1State.InnerState.encode; simp only [encodeMessage, hkT, hraw_len]; unfold $ChEncRaw; (try simp only [List.append_assoc]); (try rfl)
  have hpos_msg := encodeMessage_pos $ChEncRaw $outerTag ⟨uc, f2⟩ ⟨by decide, by decide⟩
  have hbsHdr_lt : bsHdr.length < cap := by have hf := hfit; dsimp only [V1State.InnerState.encode] at hf; omega
  have hc0 : cap ≠ 0 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hinner_lt63 : innerLen < 2 ^ 63 := by rw [hch_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega
  dsimp only [V1StatePBOwn, $ChOwn:ident]
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, Carbon.sepExists_sepConj_right]; exact Entails.rfl) ?_
  refine Reaches.exists_left fun tailV1 => Reaches.mono_pre
    (show _ ⊢ ⌜(sp + 0x12e0#64).toNat + 0xe0 ≤ 2 ^ 64 ∧ tailV1.length = $tailByteLen⌝ ∗ ⌜((sp + 0x12e0#64) + 8#64).toNat + $chSize ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rArm ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsHdr ∗
        $fieldConj ∗ (ptsToU64 (sp + 0x12e0#64) .full $discWord ∗ ptsTo (sp + $tailSpOff) .full tailV1 ∗ frame)) by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (Reaches.pure_left fun hbdV1 => Reaches.pure_left fun hbdCh => ?_)
  let v1Shell : SepProp := ptsToU64 (sp + 0x12e0#64) .full $discWord ∗ ptsTo (sp + $tailSpOff) .full tailV1 ∗ frame
  have hcloseV1 : ($fieldConj ∗ v1Shell) ⊢ V1StatePBOwn block (sp + 0x12e0#64) .full ⟨some ($innerCtor ⟨uc, f2⟩)⟩ ∗ frame := by
    have hp := pure_sepConj_intro_left hbdV1 (pure_sepConj_intro_left hbdCh (Entails.rfl : $fieldConj ∗ v1Shell ⊢ $fieldConj ∗ v1Shell))
    dsimp only [V1StatePBOwn, $ChOwn:ident]; rw [sepExists_sepConj_left]
    refine Entails.trans hp (Entails.trans ?_ (sepExists_intro _ tailV1)); dsimp only [v1Shell]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn rArm ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
    SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsHdr ∗ $fieldConj ∗ v1Shell by dsimp only [v1Shell]; sep_perm) ?_))

set_option hygiene false in
local macro "prove_v1_enc_callee_2field" innerCtor:ident "," outerTag:term "," tagByte:term "," discWord:term ","
    loc1:num "," eqOff1:num "," brUc1:num "," callUcLen1:num "," brHi1:num "," midNoneOff:term "," midSomeOff:term "," loc2None:num "," loc2Some:num ","
    brF2Len:num "," callF2Len:num "," brHi2:num "," endNoneOff:term "," endSomeOff:term "," loc3None:num "," loc3Some:num "," brHs3:num "," callVar3:num ","
    brUcEnc3:num "," callUcEnc3:num "," brF2Enc3:num "," tailSteps:num "," tailOff:term "," tailThm:ident "," ChOwn:ident "," ChEncRaw:ident "," tailSpOff:term ","
    tailByteLen:num "," chSize:term "," OptUcOwn:ident "," peekUc:ident "," ucLenThm:ident "," ucEncThm:ident "," ucEncRaw:ident "," ucEncLen:ident ","
    f2SpOff:term "," OptF2Own:ident "," peekF2:ident "," f2LenThm:ident "," f2EncRaw:ident "," f2EncLen:ident "," f2Tag:term : term => `(by
  v1_2field_open $innerCtor, $outerTag, $tagByte, $discWord, $ChOwn, $ChEncRaw, $tailSpOff, $tailByteLen, $chSize, $ucEncRaw, $f2EncRaw, $f2Tag,
    ($OptUcOwn block (sp + 0x12e8#64) .full uc ∗ $OptF2Own block (sp + $f2SpOff) .full f2)
  suffices hMid : ∀ (rM : MachineRegs) (wUc : BitVec 64), EncodeSavedRegs rb0 rb rM sretPtr →
      rM.x20 = sp + 0x1260#64 → rM.x22 = wUc → ((wUc + 1#64 == 0#64) = true ↔ uc = none) → rM.x26 = BitVec.ofNat 64 f1Len →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + $midSomeOff)
        (ctx ∗ regsOwn rM ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsHdr ++ [$tagByte]) ∗
          $OptUcOwn block (sp + 0x12e8#64) .full uc ∗ $OptF2Own block (sp + $f2SpOff) .full f2 ∗ v1Shell) post by
    refine $peekUc (sp + 0x12e8#64) .full uc (by sep_frame; exact Entails.rfl) fun wUc restUc hwUc_iff hrepUc => ?_
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ (regsOwn rArm ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
      SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsHdr ∗ ptsToU64 (sp + 0x12e8#64) .full wUc ∗ restUc ∗ $OptF2Own block (sp + $f2SpOff) .full f2 ∗ v1Shell) by sep_perm) ?_
    refine reaches_with_subAtom encSub1e6cAtom 0x1e6c $loc1 hcode encSub1e6cAtom_ok (by decide) ?_; intro pl1 ctx1 _hsub1
    have _ : SepPersistent ctx1 := inferInstance; have hno_ven1 : ∀ id off, pl1.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
    have hspA : rArm.sp = sp := hs.1; (conv in regsOwn rArm => rw [show rArm = { rArm with sp := sp } by cases rArm; subst hspA; rfl])
    sym_open_inv SpqrByteVecCapOwn as ⟨hv24, _, _, hbufNe, hbufBd⟩
    have hvf : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨hv24, hcap63, hbufNe, hbufBd⟩
    simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to $eqOff1; sym_branch hbeq0
    · exact False.elim (bv64_cap_ne_len hbsHdr_lt hcap63 hbeq0)
    · rw [uninit_split_at bufPtr bsHdr.length 1 cap (by omega) hbufBd]; sym_steps to $brUc1
      rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte bsHdr $tagByte hvf (by omega)]; sym_branch hbr_uc1
      · have huc_none : uc = none := hwUc_iff.mp hbr_uc1; have hf1_0 : f1Len = 0 := by simp [f1Len, huc_none, encodeOptMessage]
        refine exit_subAtom $midNoneOff (by dsimp only [pl1]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); (try rfl)) ?_
        refine reaches_with_subAtom encSub2434Atom 0x2434 $loc2None hcode encSub2434Atom_ok (by decide) ?_; intro pl2a ctx2a _
        have _ : SepPersistent ctx2a := inferInstance; sym_steps to $loc2Some
        refine exit_subAtom $midSomeOff (by dsimp only [pl2a]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); (try rfl)) ?_
        exact reaches_perm_from_2nd (hMid _ wUc (encodeSavedRegs_step hs (hsp := hspA.symm)) rfl rfl hwUc_iff (by simp [hf1_0])) (by sep_rw [hrepUc]; sep_perm)
      · cases huc : uc with
        | none => exact False.elim (Bool.eq_false_iff.mp hbr_uc1 (hwUc_iff.mpr huc))
        | some u =>
          have _hv_uc := hno_ven1 encSub1e6cAtom.id $callUcLen1; sym_steps to $callUcLen1; rw [huc] at hrepUc
          refine Reaches.mono_pre (sepConj_mono_right ctx1 (sepConj_mono_right _
            (Entails.trans (show _ ⊢ (ptsToU64 (sp + 0x12e8#64) .full wUc ∗ restUc) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrepUc)))) ?_
          dsimp only [$OptUcOwn:ident]
          have hf1_eq : f1Len = 1 + varintLen (BitVec.ofNat 64 ($ucEncLen u)) + $ucEncLen u := by
            dsimp only [f1Len]; rw [huc, encodeOptMessage_length $ucEncRaw 1#32 (some u) ⟨by decide, by decide⟩]; (try rfl)
          have hu_lt63 : $ucEncLen u < 2 ^ 63 := by have := (varintLen_bounds (BitVec.ofNat 64 ($ucEncLen u))).1; omega
          (conv in regsOwn _ => try simp only [BitVec.add_assoc, BitVec.reduceAdd])
          sym_call (liftAtomOk encSub1e6cAtom 0x1e6c ($ucLenThm block (sp + 0x12e8#64) .full u hctx))
          refine reaches_pull_pure_4 fun hx0_u => ?_; have hcs1 := hcs; (conv in regsOwn _ => rw [hx0_u]); sym_steps to $brHi1; sym_branch hbr_hi1
          · refine exit_subAtom $midSomeOff (by dsimp only [pl1]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); (try rfl)) ?_
            have hx26_eq : BitVec.ofNat 64 ($ucEncLen u) + (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ($ucEncLen u) ||| 1#64)) ^^^ 63#64) +
                (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ($ucEncLen u) ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6) + 1#64 =
                BitVec.ofNat 64 f1Len := by (try rw [ubfm_lsr6]); rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hf1_eq]
            exact reaches_perm_from_2nd (hMid _ wUc (encodeSavedRegs_post_call hs hcs1) rfl rfl hwUc_iff (by dsimp only; (try rw [ubfm_lsr6]); exact hx26_eq))
              (by rw [huc]; dsimp only [$OptUcOwn:ident]; sep_perm)
          · (try rw [ubfm_lsr6] at hbr_hi1); rw [hw_clz_lsr6_eq_varintLen] at hbr_hi1
            exact False.elim (msg_wrap_hi_false (by have := (varintLen_bounds (BitVec.ofNat 64 ($ucEncLen u))).1; omega) hbr_hi1)
  intro rM wUc hsM hx20M hx22M hwUc_iff hx26M
  suffices hEnd : ∀ (rE : MachineRegs) (wF2 : BitVec 64), EncodeSavedRegs rb0 rb rE sretPtr →
      rE.x20 = sp + 0x1260#64 → rE.x22 = wUc → rE.x24 = sp + 0x1260#64 → rE.x25 = wF2 →
      ((wF2 + 1#64 == 0#64) = true ↔ f2 = none) → rE.x26 = BitVec.ofNat 64 f1Len → rE.x8 = BitVec.ofNat 64 f2Len →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + $endSomeOff)
        (ctx ∗ regsOwn rE ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsHdr ++ [$tagByte]) ∗
          $OptUcOwn block (sp + 0x12e8#64) .full uc ∗ $OptF2Own block (sp + $f2SpOff) .full f2 ∗ v1Shell) post by
    refine $peekF2 (sp + $f2SpOff) .full f2 (by sep_frame; exact Entails.rfl) fun wF2 restF2 hwF2_iff hrepF2 => ?_
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ (regsOwn rM ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
      SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsHdr ++ [$tagByte]) ∗ $OptUcOwn block (sp + 0x12e8#64) .full uc ∗ ptsToU64 (sp + $f2SpOff) .full wF2 ∗ restF2 ∗ v1Shell) by sep_perm) ?_
    refine reaches_with_subAtom encSub2434Atom 0x2434 $loc2Some hcode encSub2434Atom_ok (by decide) ?_; intro pl2 ctx2 _
    have _ : SepPersistent ctx2 := inferInstance; have hno_ven2 : ∀ id off, pl2.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers; have hspM : rM.sp = sp := hsM.1
    (conv in regsOwn rM => rw [show rM = { rM with sp := sp, x20 := sp + 0x1260#64, x22 := wUc, x26 := BitVec.ofNat 64 f1Len } by
      cases rM; subst hspM hx20M hx22M hx26M; rfl])
    sym_steps to $brF2Len; sym_branch hbr_f2
    · have hf2_none : f2 = none := hwF2_iff.mp hbr_f2; have hf2_0 : f2Len = 0 := by simp [f2Len, hf2_none, encodeOptMessage]
      refine exit_subAtom $endNoneOff (by dsimp only [pl2]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); (try rfl)) ?_
      refine reaches_with_subAtom encSub283cAtom 0x283c $loc3None hcode encSub283cAtom_ok (by decide) ?_; intro pl3a ctx3a _
      have _ : SepPersistent ctx3a := inferInstance; sym_steps to $loc3Some
      refine exit_subAtom $endSomeOff (by dsimp only [pl3a]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); (try rfl)) ?_
      exact reaches_perm_from_2nd (hEnd _ wF2 (encodeSavedRegs_step hsM (hsp := hspM.symm)) rfl rfl rfl rfl hwF2_iff rfl (by simp [hf2_0])) (by sep_rw [hrepF2]; sep_perm)
    · cases hf2 : f2 with
      | none => exact False.elim (Bool.eq_false_iff.mp hbr_f2 (hwF2_iff.mpr hf2))
      | some p2 =>
        have _hv_f2 := hno_ven2 encSub2434Atom.id $callF2Len; sym_steps to $callF2Len; rw [hf2] at hrepF2
        refine Reaches.mono_pre (sepConj_mono_right ctx2 (sepConj_mono_right _
          (Entails.trans (show _ ⊢ (ptsToU64 (sp + $f2SpOff) .full wF2 ∗ restF2) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrepF2)))) ?_
        dsimp only [$OptF2Own:ident]
        have hf2_eq : f2Len = 1 + varintLen (BitVec.ofNat 64 ($f2EncLen p2)) + $f2EncLen p2 := by
          dsimp only [f2Len]; rw [hf2, encodeOptMessage_length $f2EncRaw $f2Tag (some p2) ⟨by decide, by decide⟩]; (try rfl)
        have hp2_lt63 : $f2EncLen p2 < 2 ^ 63 := by have := (varintLen_bounds (BitVec.ofNat 64 ($f2EncLen p2))).1; omega
        (conv in regsOwn _ => try simp only [BitVec.add_assoc, BitVec.reduceAdd])
        sym_call (liftAtomOk encSub2434Atom 0x2434 ($f2LenThm block (sp + $f2SpOff) .full p2 hctx))
        refine reaches_pull_pure_4 fun hx0_p2 => ?_; have hcs2 := hcs; (conv in regsOwn _ => rw [hx0_p2]); sym_steps to $brHi2; sym_branch hbr_hi2
        · refine exit_subAtom $endSomeOff (by dsimp only [pl2]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); (try rfl)) ?_
          have hx8_eq : BitVec.ofNat 64 ($f2EncLen p2) + (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ($f2EncLen p2) ||| 1#64)) ^^^ 63#64) +
              (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ($f2EncLen p2) ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6) + 1#64 =
              BitVec.ofNat 64 f2Len := by (try rw [ubfm_lsr6]); rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hf2_eq]
          exact reaches_perm_from_2nd (hEnd _ wF2 (encodeSavedRegs_post_call hsM hcs2) rfl rfl rfl rfl hwF2_iff rfl (by dsimp only; (try rw [ubfm_lsr6]); exact hx8_eq))
            (by rw [hf2]; dsimp only [$OptF2Own:ident]; sep_perm)
        · (try rw [ubfm_lsr6] at hbr_hi2); rw [hw_clz_lsr6_eq_varintLen] at hbr_hi2
          exact False.elim (msg_wrap_hi_false (by have := (varintLen_bounds (BitVec.ofNat 64 ($f2EncLen p2))).1; omega) hbr_hi2)
  intro rE wF2 hsE hx20E hx22E hx24E hx25E hwF2_iff hx26E hx8E
  refine reaches_with_subAtom encSub283cAtom 0x283c $loc3Some hcode encSub283cAtom_ok (by decide) ?_; intro pl3 ctx3 _
  have _ : SepPersistent ctx3 := inferInstance; have hno_ven3 : ∀ id off, pl3.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  have _hv_var3 := hno_ven3 encSub283cAtom.id $callVar3; have hspE : rE.sp = sp := hsE.1
  (conv in regsOwn rE => rw [show rE = { rE with sp := sp, x8 := BitVec.ofNat 64 f2Len, x20 := sp + 0x1260#64, x22 := wUc, x24 := sp + 0x1260#64, x25 := wF2, x26 := BitVec.ofNat 64 f1Len } by
    cases rE; subst hspE hx8E hx20E hx22E hx24E hx25E hx26E; rfl])
  sym_steps to $brHs3; sym_branch hbr_hs3
  · exact False.elim (adds_ofNat_hs_false (by dsimp only [innerLen] at hinner_lt63; omega) hbr_hs3)
  · sym_steps to $callVar3; (conv in regsOwn _ => rw [ofNat_add_comm_eq])
    have _hfit_v : bsHdr.length + 1 + (encodeVarint (BitVec.ofNat 64 innerLen)).length ≤ cap := by
      rw [hch_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega
    sym_call (liftAtomOk encSub283cAtom 0x283c (ratchet_encode_varint_cap_atom_ok (BitVec.ofNat 64 innerLen) (sp + 0x590#64) bufPtr cap (bsHdr ++ [$tagByte]) hctx))
    have hcs_v := hcs; generalize hbsV_def : (bsHdr ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 innerLen) = bsV
    suffices hAfterUc : ∀ rU : MachineRegs, EncodeSavedRegs rb0 rb rU sretPtr → rU.x24 = sp + 0x1260#64 → rU.x25 = wF2 →
        Reaches onExit (pl3.atomAddr encSub283cAtom.id + BitVec.ofNat 64 $brF2Enc3)
          (ctx3 ∗ regsOwn rU ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
            SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsV ++ encodeOptMessage $ucEncRaw 1#32 uc) ∗
            $OptUcOwn block (sp + 0x12e8#64) .full uc ∗ $OptF2Own block (sp + $f2SpOff) .full f2 ∗ v1Shell) post by
      sym_steps to $brUcEnc3; sym_branch hbr_uce
      · exact reaches_perm_from_2nd (hAfterUc _ (encodeSavedRegs_post_call hsE hcs_v) rfl rfl) (by simp only [hwUc_iff.mp hbr_uce, encodeOptMessage, List.append_nil]; sep_perm)
      · cases huc : uc with
        | none => exact False.elim (Bool.eq_false_iff.mp hbr_uce (hwUc_iff.mpr huc))
        | some u =>
          have _hv_uce := hno_ven3 encSub283cAtom.id $callUcEnc3; sym_steps to $callUcEnc3
          dsimp only [$OptUcOwn:ident]; (conv in regsOwn _ => try simp only [BitVec.add_assoc, BitVec.reduceAdd])
          have _hfit_u : bsV.length + (encodeMessage $ucEncRaw 1#32 u).length ≤ cap := by
            rw [← hbsV_def]; rw [hch_eq, huc] at hfit; simp [encodeOptMessage, List.length_append] at hfit ⊢; omega
          sym_call (liftAtomOk encSub283cAtom 0x283c ($ucEncThm block (sp + 0x12e8#64) (sp + 0x590#64) bufPtr .full u cap bsV hpl hctx ($ucLenThm block (sp + 0x12e8#64) .full u hctx)))
          exact reaches_perm_from_2nd (hAfterUc _ (encodeSavedRegs_post_call2 hsE hcs_v hcs) rfl rfl) (by rw [huc]; dsimp only [$OptUcOwn:ident, encodeOptMessage]; sep_perm)
    intro rU hsU hx24U hx25U; generalize hbsU_def : bsV ++ encodeOptMessage $ucEncRaw 1#32 uc = bsU; have hspU : rU.sp = sp := hsU.1
    (conv in regsOwn rU => rw [show rU = { rU with sp := sp, x24 := sp + 0x1260#64, x25 := wF2 } by cases rU; subst hspU hx24U hx25U; rfl])
    sym_steps; sym_branch hbr_f2e
    · have hf2_n := hwF2_iff.mp hbr_f2e
      refine exit_subAtom 0x184c#64 (by dsimp only [pl3]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]); (try rfl)) ?_
      have hbs_fin : bsU = bsHdr ++ V1State.InnerState.encode ($innerCtor ⟨uc, f2⟩) := by rw [← hbsU_def, ← hbsV_def, hch_eq, hf2_n]; simp [encodeOptMessage, List.append_assoc]
      exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hsU (hsp := hspU.symm)) rfl) (by rw [hbs_fin]; sep_rw [hcloseV1]; sep_perm)
    · cases hf2 : f2 with
      | none => exact False.elim (Bool.eq_false_iff.mp hbr_f2e (hwF2_iff.mpr hf2))
      | some p2 =>
        sym_steps $tailSteps; refine exit_subAtom $tailOff (by dsimp only [pl3]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); (try rfl)) ?_; dsimp only [$OptF2Own:ident]
        have hfit_p2 : bsU.length + (encodeMessage $f2EncRaw $f2Tag p2).length ≤ cap := by
          rw [← hbsU_def, ← hbsV_def]; rw [hch_eq, hf2] at hfit; simp only [encodeOptMessage, List.length_append, List.length_singleton] at hfit ⊢; omega
        refine reaches_perm_from_2nd ($tailThm (block := block) (bufPtr := bufPtr) (msgPtr := sp + $f2SpOff) p2 bsU
          (ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ $OptUcOwn block (sp + 0x12e8#64) .full uc ∗ v1Shell)
          hpl hctx (encodeSavedRegs_step hsU (hsp := hspU.symm)) rfl rfl hsp0_al hsp0_bnd hstack hfit_p2
          fun rEnd hsEnd hx25End => reaches_perm_from_2nd (hk rEnd hsEnd hx25End) ?_) (by sep_perm)
        have hbs_fin : bsU ++ encodeMessage $f2EncRaw $f2Tag p2 = bsHdr ++ V1State.InnerState.encode ($innerCtor ⟨uc, f2⟩) := by
          rw [← hbsU_def, ← hbsV_def, hch_eq, hf2]; simp [encodeOptMessage, List.append_assoc]
        rw [hbs_fin]; rw [hf2]; rw [hf2] at hcloseV1; dsimp only [$OptF2Own:ident, sp] at hcloseV1 ⊢; sep_rw [hcloseV1]; sep_perm)

set_option maxHeartbeats 400000 in
theorem v1_enc_ek_sent_ct1_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rArm : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat} (v : V1State.Chunked.EkSentCt1Received) (bsHdr : List (BitVec 8)) (frame : SepProp)
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rArm sretPtr)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : 176 ≤ calleeStack)
    (hcap31 : cap < 2 ^ 31) (hfit : bsHdr.length + (V1State.InnerState.encode (.ekSentCt1Received v)).length ≤ cap) :
    V1ArmEncodeOk onExit pl ctx block rb0 rb rArm sretPtr bufPtr cap calleeStack 0x1e6c#64 (.ekSentCt1Received v) bsHdr frame post :=
  prove_v1_enc_callee_2field V1State.InnerState.ekSentCt1Received, 5#32, 42#8, 0x8000000000000004#64, 0x000, 0x00c, 0x034, 0x03c, 0x064,
    0x2514#64, 0x2518#64, 0x0e0, 0x0e4, 0x0f4, 0x0fc, 0x124, 0x283c#64, 0x2840#64, 0x000, 0x004, 0x008, 0x010, 0x018, 0x024, 0x028, 1, 0x2874#64, step_tail_polyDec3_2874,
    ChunkedEkSentCt1ReceivedPBOwn, V1State.Chunked.EkSentCt1Received.encodeRaw, 0x1378#64, 72, 0x90, OptUnchunkedEkSentCt1ReceivedPBOwn, reaches_peek_optUcEkCt1_word0,
    enc_len_uc_ek_sent_ct1_recv_ok, msg_enc_ek_sent_ct1_received_cap_atom_ok, V1State.Unchunked.EkSentCt1Received.encodeRaw, V1State.Unchunked.EkSentCt1Received.encodedLen,
    0x1350#64, OptPolyDecoderPBOwn, reaches_peek_optPolyDec_word0, enc_len_poly_decoder_ok, PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, 3#32

set_option maxHeartbeats 400000 in
theorem v1_enc_ct1_ack_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rArm : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat} (v : V1State.Chunked.Ct1Acknowledged) (bsHdr : List (BitVec 8)) (frame : SepProp)
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rArm sretPtr)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : 176 ≤ calleeStack)
    (hcap31 : cap < 2 ^ 31) (hfit : bsHdr.length + (V1State.InnerState.encode (.ct1Acknowledged v)).length ≤ cap) :
    V1ArmEncodeOk onExit pl ctx block rb0 rb rArm sretPtr bufPtr cap calleeStack 0x1ed8#64 (.ct1Acknowledged v) bsHdr frame post :=
  prove_v1_enc_callee_2field V1State.InnerState.ct1Acknowledged, 10#32, 82#8, 0x8000000000000009#64, 0x06c, 0x078, 0x0a0, 0x0a8, 0x0d0,
    0x2560#64, 0x2564#64, 0x12c, 0x130, 0x140, 0x148, 0x170, 0x2884#64, 0x2888#64, 0x048, 0x04c, 0x050, 0x058, 0x060, 0x06c, 0x070, 2, 0x2bcc#64, step_tail_polyDec2_2bcc,
    ChunkedCt1AcknowledgedPBOwn, V1State.Chunked.Ct1Acknowledged.encodeRaw, 0x1390#64, 48, 0xa8, OptUnchunkedCt1SentPBOwn, reaches_peek_optUcCt1Sent_word0,
    enc_len_uc_ct1_sent_ok, msg_enc_ct1_sent_cap_atom_ok, V1State.Unchunked.Ct1Sent.encodeRaw, V1State.Unchunked.Ct1Sent.encodedLen,
    0x1368#64, OptPolyDecoderPBOwn, reaches_peek_optPolyDec_word0, enc_len_poly_decoder_ok, PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, 2#32

set_option maxHeartbeats 400000 in
theorem v1_enc_ct1_received_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rArm : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat} (v : V1State.Chunked.Ct1Received) (bsHdr : List (BitVec 8)) (frame : SepProp)
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rArm sretPtr)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : 176 ≤ calleeStack)
    (hcap31 : cap < 2 ^ 31) (hfit : bsHdr.length + (V1State.InnerState.encode (.ct1Received v)).length ≤ cap) :
    V1ArmEncodeOk onExit pl ctx block rb0 rb rArm sretPtr bufPtr cap calleeStack 0x20b8#64 (.ct1Received v) bsHdr frame post :=
  prove_v1_enc_callee_2field V1State.InnerState.ct1Received, 4#32, 34#8, 0x8000000000000003#64, 0x24c, 0x258, 0x280, 0x288, 0x2b0,
    0x25ac#64, 0x25b0#64, 0x178, 0x17c, 0x18c, 0x194, 0x1bc, 0x28c0#64, 0x28c4#64, 0x084, 0x088, 0x08c, 0x094, 0x09c, 0x0a8, 0x0ac, 2, 0x2de8#64, step_tail_polyEnc_2de8,
    ChunkedCt1ReceivedPBOwn, V1State.Chunked.Ct1Received.encodeRaw, 0x1388#64, 56, 0xa0, OptUnchunkedEkSentCt1ReceivedPBOwn, reaches_peek_optUcEkCt1_word0,
    enc_len_uc_ek_sent_ct1_recv_ok, msg_enc_ek_sent_ct1_received_cap_atom_ok, V1State.Unchunked.EkSentCt1Received.encodeRaw, V1State.Unchunked.EkSentCt1Received.encodedLen,
    0x1350#64, OptPolyEncoderPBOwn, reaches_peek_optPolyEnc_word0, enc_len_poly_encoder_ok, PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, 2#32

/-! ## 4. Template B: 2 Reordered 0-Vec 2-Field Arms (`noHeaderReceived`, `ct2Sampled`) -/

set_option hygiene false in
local macro "prove_v1_enc_reord_2field" innerCtor:ident "," outerTag:term "," tagByte:term "," discWord:term ","
    loc1:num "," eqOff1:num "," brUc1:num "," midSomeOff:term "," midAfterUcOff:term "," loc2Some:num "," callUcLen2:num "," brLs2:num ","
    loc2F2:num "," brF2Len2:num "," callF2Len2:num "," brHi2:num "," loc2Join:num "," brHs2:num "," callVar2:num "," brUcEnc2:num ","
    eqUcHdr2:num "," callUcLenEnc2:num "," callUcVar2:num "," brEp2:num "," eqEp2:num "," callEpVar2:num ","
    brAuth2:num "," callAuth2:num "," loc2F2Enc:num "," tailOff:term "," tailThm:ident ","
    ChOwn:ident "," ChEncRaw:ident "," tailSpOff:term "," tailByteLen:num "," chSize:term ","
    ucSpOff:term "," epSpOff:term "," OptUcOwn:ident "," UcOwn:ident "," peekUc:ident "," ucLenThm:ident "," ucEncRaw:ident "," ucEncLen:ident ","
    OptF2Own:ident "," peekF2:ident "," f2LenThm:ident "," f2EncRaw:ident "," f2EncLen:ident : term => `(by
  v1_2field_open $innerCtor, $outerTag, $tagByte, $discWord, $ChOwn, $ChEncRaw, $tailSpOff, $tailByteLen, $chSize, $ucEncRaw, $f2EncRaw, 2#32,
    ($OptF2Own block (sp + 0x12e8#64) .full f2 ∗ $OptUcOwn block (sp + $ucSpOff) .full uc)
  refine $peekUc (sp + $ucSpOff) .full uc (by sep_frame; exact Entails.rfl) fun wUc restUc hwUc2 hwUc1 hrepUc => ?_
  suffices hF2Stage : ∀ rM : MachineRegs, EncodeSavedRegs rb0 rb rM sretPtr → rM.x20 = sp + 0x1260#64 → rM.x22 = wUc → rM.x25 = BitVec.ofNat 64 f1Len →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + $midAfterUcOff)
        (ctx ∗ regsOwn rM ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsHdr ++ [$tagByte]) ∗
          $OptF2Own block (sp + 0x12e8#64) .full f2 ∗ $OptUcOwn block (sp + $ucSpOff) .full uc ∗ v1Shell) post by
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ (regsOwn rArm ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
      SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsHdr ∗ $OptF2Own block (sp + 0x12e8#64) .full f2 ∗ ptsToU64 (sp + $ucSpOff) .full wUc ∗ restUc ∗ v1Shell) by sep_perm) ?_
    refine reaches_with_subAtom encSub1e6cAtom 0x1e6c $loc1 hcode encSub1e6cAtom_ok (by decide) ?_; intro pl1 ctx1 _
    have _ : SepPersistent ctx1 := inferInstance; have hspA : rArm.sp = sp := hs.1
    (conv in regsOwn rArm => rw [show rArm = { rArm with sp := sp } by cases rArm; subst hspA; rfl])
    sym_open_inv SpqrByteVecCapOwn as ⟨hv24, _, _, hbufNe, hbufBd⟩; have hvf : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨hv24, hcap63, hbufNe, hbufBd⟩
    simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to $eqOff1; sym_branch hbeq0
    · exact False.elim (bv64_cap_ne_len hbsHdr_lt hcap63 hbeq0)
    · rw [uninit_split_at bufPtr bsHdr.length 1 cap (by omega) hbufBd]; sym_steps to $brUc1
      rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte bsHdr $tagByte hvf (by omega)]; sym_branch hbr_uc1
      · cases huc : uc with
        | none => exfalso; simp [bne, hwUc2.mpr huc] at hbr_uc1
        | some u =>
          refine exit_subAtom $midSomeOff (by dsimp only [pl1]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); (try rfl)) ?_; rw [huc] at hrepUc
          refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right _
            (Entails.trans (show _ ⊢ (ptsToU64 (sp + $ucSpOff) .full wUc ∗ restUc) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrepUc)))) ?_
          refine reaches_with_subAtom encSub2434Atom 0x2434 $loc2Some hcode encSub2434Atom_ok (by decide) ?_; intro pl2a ctx2a _
          have _ : SepPersistent ctx2a := inferInstance
          have hno_ven2a : ∀ id off, pl2a.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers; have _hv_uc := hno_ven2a encSub2434Atom.id $callUcLen2
          dsimp only [$OptUcOwn:ident]; sym_steps to $callUcLen2; (conv in regsOwn _ => try simp only [BitVec.add_assoc, BitVec.reduceAdd])
          have hf1_eq : f1Len = 1 + varintLen (BitVec.ofNat 64 ($ucEncLen u)) + $ucEncLen u := by
            dsimp only [f1Len]; rw [huc, encodeOptMessage_length $ucEncRaw 1#32 (some u) ⟨by decide, by decide⟩]; (try rfl)
          have hu_lt63 : $ucEncLen u < 2 ^ 63 := by have := (varintLen_bounds (BitVec.ofNat 64 ($ucEncLen u))).1; omega
          sym_call (liftAtomOk encSub2434Atom 0x2434 ($ucLenThm block (sp + $ucSpOff) .full u hctx))
          refine reaches_pull_pure_4 fun hx0_u => ?_; have hcs1 := hcs; (conv in regsOwn _ => rw [hx0_u]); sym_steps to $brLs2; sym_branch hbr_ls2
          · (try rw [ubfm_lsr6] at hbr_ls2); rw [hw_clz_lsr6_eq_varintLen] at hbr_ls2
            exact False.elim (msg_wrap_ls_false (by have := (varintLen_bounds (BitVec.ofNat 64 ($ucEncLen u))).1; omega) hbr_ls2)
          · refine exit_subAtom $midAfterUcOff (by dsimp only [pl2a]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); (try rfl)) ?_
            have hx25_eq : BitVec.ofNat 64 ($ucEncLen u) + (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ($ucEncLen u) ||| 1#64)) ^^^ 63#64) +
                (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ($ucEncLen u) ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6) + 1#64 =
                BitVec.ofNat 64 f1Len := by (try rw [ubfm_lsr6]); rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hf1_eq]
            exact reaches_perm_from_2nd (hF2Stage _ (encodeSavedRegs_post_call hs hcs1) rfl rfl (by dsimp only; (try rw [ubfm_lsr6]); exact hx25_eq))
              (by rw [huc]; dsimp only [$OptUcOwn:ident]; sep_perm)
      · have huc_none : uc = none := hwUc2.mp (by simpa [bne] using hbr_uc1); have hf1_0 : f1Len = 0 := by simp [f1Len, huc_none, encodeOptMessage]
        sym_steps; refine exit_subAtom $midAfterUcOff (by dsimp only [pl1]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); (try rfl)) ?_
        exact reaches_perm_from_2nd (hF2Stage _ (encodeSavedRegs_step hs (hsp := hspA.symm)) rfl rfl (by simp [hf1_0])) (by sep_rw [hrepUc]; sep_perm)
  intro rM hsM hx20M hx22M hx25M
  refine $peekF2 (sp + 0x12e8#64) .full f2 (by sep_frame; exact Entails.rfl) fun wF2 restF2 hwF2_iff hrepF2 => ?_
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ (regsOwn rM ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
    SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsHdr ++ [$tagByte]) ∗ ptsToU64 (sp + 0x12e8#64) .full wF2 ∗ restF2 ∗ $OptUcOwn block (sp + $ucSpOff) .full uc ∗ v1Shell) by sep_perm) ?_
  refine reaches_with_subAtom encSub2434Atom 0x2434 $loc2F2 hcode encSub2434Atom_ok (by decide) ?_; intro pl2 ctx2 _
  have _ : SepPersistent ctx2 := inferInstance; have hno_ven2 : ∀ id off, pl2.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers; have hspM : rM.sp = sp := hsM.1
  (conv in regsOwn rM => rw [show rM = { rM with sp := sp, x20 := sp + 0x1260#64, x22 := wUc, x25 := BitVec.ofNat 64 f1Len } by cases rM; subst hspM hx20M hx22M hx25M; rfl])
  suffices hJoin : ∀ rJ : MachineRegs, EncodeSavedRegs rb0 rb rJ sretPtr →
      rJ.x20 = sp + 0x1260#64 → rJ.x22 = wUc → rJ.x24 = wF2 → rJ.x25 = BitVec.ofNat 64 f1Len → rJ.x8 = BitVec.ofNat 64 f2Len →
      Reaches onExit (pl2.atomAddr encSub2434Atom.id + BitVec.ofNat 64 $loc2Join)
        (ctx2 ∗ regsOwn rJ ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsHdr ++ [$tagByte]) ∗
          $OptF2Own block (sp + 0x12e8#64) .full f2 ∗ $OptUcOwn block (sp + $ucSpOff) .full uc ∗ v1Shell) post by
    sym_steps to $brF2Len2; sym_branch hbr_f2
    · have hf2_n := hwF2_iff.mp hbr_f2; have hf2_0 : f2Len = 0 := by simp [f2Len, hf2_n, encodeOptMessage]
      sym_steps to $loc2Join; exact reaches_perm_from_2nd (hJoin _ (encodeSavedRegs_step hsM (hsp := hspM.symm)) rfl rfl rfl rfl (by simp [hf2_0])) (by sep_rw [hrepF2]; sep_perm)
    · cases hf2 : f2 with
      | none => exact False.elim (Bool.eq_false_iff.mp hbr_f2 (hwF2_iff.mpr hf2))
      | some p2 =>
        have _hv_f2 := hno_ven2 encSub2434Atom.id $callF2Len2; sym_steps to $callF2Len2; rw [hf2] at hrepF2
        refine Reaches.mono_pre (sepConj_mono_right ctx2 (sepConj_mono_right _
          (Entails.trans (show _ ⊢ (ptsToU64 (sp + 0x12e8#64) .full wF2 ∗ restF2) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrepF2)))) ?_
        dsimp only [$OptF2Own:ident]
        have hf2_eq : f2Len = 1 + varintLen (BitVec.ofNat 64 ($f2EncLen p2)) + $f2EncLen p2 := by
          dsimp only [f2Len]; rw [hf2, encodeOptMessage_length $f2EncRaw 2#32 (some p2) ⟨by decide, by decide⟩]; (try rfl)
        have hp2_lt63 : $f2EncLen p2 < 2 ^ 63 := by have := (varintLen_bounds (BitVec.ofNat 64 ($f2EncLen p2))).1; omega
        (conv in regsOwn _ => try simp only [BitVec.add_assoc, BitVec.reduceAdd])
        sym_call (liftAtomOk encSub2434Atom 0x2434 ($f2LenThm block (sp + 0x12e8#64) .full p2 hctx))
        refine reaches_pull_pure_4 fun hx0_p2 => ?_; have hcs2 := hcs; (conv in regsOwn _ => rw [hx0_p2]); sym_steps to $brHi2; sym_branch hbr_hi2
        · have hx8_eq : BitVec.ofNat 64 ($f2EncLen p2) + (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ($f2EncLen p2) ||| 1#64)) ^^^ 63#64) +
              (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ($f2EncLen p2) ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6) + 1#64 =
              BitVec.ofNat 64 f2Len := by (try rw [ubfm_lsr6]); rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hf2_eq]
          exact reaches_perm_from_2nd (hJoin _ (encodeSavedRegs_post_call hsM hcs2) rfl rfl rfl rfl (by dsimp only; (try rw [ubfm_lsr6]); exact hx8_eq))
            (by rw [hf2]; dsimp only [$OptF2Own:ident]; sep_perm)
        · (try rw [ubfm_lsr6] at hbr_hi2); rw [hw_clz_lsr6_eq_varintLen] at hbr_hi2
          exact False.elim (msg_wrap_hi_false (by have := (varintLen_bounds (BitVec.ofNat 64 ($f2EncLen p2))).1; omega) hbr_hi2)
  intro rJ hsJ hx20J hx22J hx24J hx25J hx8J; have hspJ : rJ.sp = sp := hsJ.1
  (conv in regsOwn rJ => rw [show rJ = { rJ with sp := sp, x8 := BitVec.ofNat 64 f2Len, x20 := sp + 0x1260#64, x22 := wUc, x24 := wF2, x25 := BitVec.ofNat 64 f1Len } by
    cases rJ; subst hspJ hx8J hx20J hx22J hx24J hx25J; rfl])
  have _hv_var2 := hno_ven2 encSub2434Atom.id $callVar2; sym_steps to $brHs2; sym_branch hbr_hs2
  · exact False.elim (adds_ofNat_hs_false (by dsimp only [innerLen] at hinner_lt63; omega) hbr_hs2)
  · sym_steps to $callVar2; (conv in regsOwn _ => rw [ofNat_add_comm_eq])
    have _hfit_v : bsHdr.length + 1 + (encodeVarint (BitVec.ofNat 64 innerLen)).length ≤ cap := by
      rw [hch_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega
    sym_call (liftAtomOk encSub2434Atom 0x2434 (ratchet_encode_varint_cap_atom_ok (BitVec.ofNat 64 innerLen) (sp + 0x590#64) bufPtr cap (bsHdr ++ [$tagByte]) hctx))
    have hcs_v := hcs; generalize hbsV_def : (bsHdr ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 innerLen) = bsV
    suffices hF2Enc : ∀ rF : MachineRegs, EncodeSavedRegs rb0 rb rF sretPtr → rF.x20 = sp + 0x1260#64 → rF.x24 = wF2 → rF.x25 = rb.x25 →
        Reaches onExit (pl2.atomAddr encSub2434Atom.id + BitVec.ofNat 64 $loc2F2Enc)
          (ctx2 ∗ regsOwn rF ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
            SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsV ++ encodeOptMessage $ucEncRaw 1#32 uc) ∗
            $OptF2Own block (sp + 0x12e8#64) .full f2 ∗ $OptUcOwn block (sp + $ucSpOff) .full uc ∗ v1Shell) post by
      sym_steps to $brUcEnc2; sym_branch hbr_uce
      · exact reaches_perm_from_2nd (hF2Enc _ (encodeSavedRegs_post_call hsJ hcs_v) rfl rfl rfl) (by simp only [hwUc2.mp hbr_uce, encodeOptMessage, List.append_nil]; sep_perm)
      · cases huc : uc with
        | none => exact False.elim (Bool.eq_false_iff.mp hbr_uce (hwUc2.mpr huc))
        | some u =>
          have hw_auth := hwUc1 u huc
          have huc_msg : encodeOptMessage $ucEncRaw 1#32 (some u) =
              [10#8] ++ (encodeVarint (BitVec.ofNat 64 ($ucEncLen u)) ++ (encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth)) := by
            have hk1 : encodeKey 1#32 .lengthDelimited = [10#8] := rfl
            dsimp only [encodeOptMessage, encodeMessage]; rw [hk1]
            change [10#8] ++ (encodeVarint (BitVec.ofNat 64 ($ucEncLen u)) ++ _) = _; unfold $ucEncRaw; (try simp only [List.append_assoc]); (try rfl)
          have hpos_uc := encodeMessage_pos $ucEncRaw 1#32 u ⟨by decide, by decide⟩
          have _hv_ul := hno_ven2 encSub2434Atom.id $callUcLenEnc2; have _hv_uv := hno_ven2 encSub2434Atom.id $callUcVar2
          sym_open_inv SpqrByteVecCapOwn as ⟨hv24, _, _, hbufNe, hbufBd⟩; have hvf : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨hv24, hcap63, hbufNe, hbufBd⟩
          have hbsV_lt : bsV.length < cap := by rw [← hbsV_def]; rw [hch_eq, huc] at hfit; dsimp only [encodeOptMessage] at hfit; simp [List.length_append] at hfit ⊢; omega
          simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to $eqUcHdr2; sym_branch hbeq_uh
          · exact False.elim (bv64_cap_ne_len hbsV_lt hcap63 hbeq_uh)
          · rw [uninit_split_at bufPtr bsV.length 1 cap (by omega) hbufBd]; sym_steps to $callUcLenEnc2
            rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte bsV 10#8 hvf (by omega)]
            dsimp only [$OptUcOwn:ident]; (conv in regsOwn _ => try simp only [BitVec.add_assoc, BitVec.reduceAdd])
            have hu_lt63 : $ucEncLen u < 2 ^ 63 := by
              rw [← hbsV_def] at *; rw [hch_eq, huc, huc_msg] at hfit; change ($ucEncRaw u).length < 2 ^ 63; unfold $ucEncRaw; simp [List.length_append] at hfit ⊢; omega
            sym_call (liftAtomOk encSub2434Atom 0x2434 ($ucLenThm block (sp + $ucSpOff) .full u hctx))
            refine reaches_pull_pure_4 fun hx0_ul => ?_; have hcs_ul := hcs; (conv in regsOwn _ => rw [hx0_ul]); sym_steps to $callUcVar2
            have _hfit_uv : bsV.length + 1 + (encodeVarint (BitVec.ofNat 64 ($ucEncLen u))).length ≤ cap := by
              rw [← hbsV_def]; rw [hch_eq, huc, huc_msg] at hfit; simp [List.length_append] at hfit ⊢; omega
            sym_call (liftAtomOk encSub2434Atom 0x2434 (ratchet_encode_varint_cap_atom_ok (BitVec.ofNat 64 ($ucEncLen u)) (sp + 0x590#64) bufPtr cap (bsV ++ [10#8]) hctx))
            have hcs_uv := hcs; generalize hbsU0_def : (bsV ++ [10#8]) ++ encodeVarint (BitVec.ofNat 64 ($ucEncLen u)) = bsU0
            dsimp only [$UcOwn:ident]
            refine reaches_extract_pure (φ := (sp + $ucSpOff).toNat + 0x38 ≤ 2 ^ 64) (by sep_frame; exact Entails.rfl) fun huc_bd => ?_
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            suffices hAuth : ∀ rA : MachineRegs, EncodeSavedRegs rb0 rb rA sretPtr →
                rA.x20 = sp + 0x1260#64 → rA.x22 = wUc → rA.x24 = wF2 → rA.x25 = rb.x25 →
                Reaches onExit (pl2.atomAddr encSub2434Atom.id + BitVec.ofNat 64 $brAuth2)
                  (ctx2 ∗ regsOwn rA ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
                    SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsU0 ++ encodeUint64Field 1#32 u.epoch) ∗
                    $OptF2Own block (sp + 0x12e8#64) .full f2 ∗ OptProtoAuthenticatorOwn block (sp + $ucSpOff) .full u.auth ∗
                    ptsToU64 (sp + $epSpOff) .full u.epoch ∗ v1Shell) post by
              sym_steps to $brEp2; sym_branch hcbz_ep
              · exact reaches_perm_from_2nd (hAuth _ (encodeSavedRegs_post_call3 hsJ hcs_v hcs_ul hcs_uv) rfl rfl rfl rfl)
                  (by simp only [eq_of_beq hcbz_ep, encodeUint64Field_zero, List.append_nil]; sep_perm)
              · have he_ep := encodeUint64Field_ne 1#32 u.epoch 8#8 rfl (fun h0 => by rw [h0] at hcbz_ep; simp at hcbz_ep)
                have _hv_ep := hno_ven2 encSub2434Atom.id $callEpVar2; have _hep_pos := encodeVarint_len_pos u.epoch
                have _hfit_ep : bsU0.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
                  rw [← hbsU0_def, ← hbsV_def]; rw [hch_eq, huc, huc_msg, he_ep] at hfit; simp [List.length_append] at hfit ⊢; omega
                sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩; simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                sym_steps to $eqEp2; sym_branch hbeq_ep
                · exact False.elim (bv64_cap_ne_len (by omega : bsU0.length < cap) hcap63 hbeq_ep)
                · rw [uninit_split_at bufPtr bsU0.length 1 cap (by omega) hbufBd]; sym_steps to $callEpVar2
                  rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte bsU0 8#8 hvf (by omega)]
                  sym_call (liftAtomOk encSub2434Atom 0x2434 (ratchet_encode_varint_cap_atom_ok u.epoch (sp + 0x590#64) bufPtr cap (bsU0 ++ [8#8]) hctx))
                  exact reaches_perm_from_2nd (hAuth _ (encodeSavedRegs_post_call4 hsJ hcs_v hcs_ul hcs_uv hcs) rfl rfl rfl rfl)
                    (by simp only [he_ep, List.append_assoc]; sep_perm)
            intro rA hsA hx20A hx22A hx24A hx25A; generalize hbsU1_def : bsU0 ++ encodeUint64Field 1#32 u.epoch = bsU1; have hspA2 : rA.sp = sp := hsA.1
            (conv in regsOwn rA => rw [show rA = { rA with sp := sp, x20 := sp + 0x1260#64, x22 := wUc, x24 := wF2, x25 := rb.x25 } by
              cases rA; subst hspA2 hx20A hx22A hx24A hx25A; rfl])
            have hpackUc : (OptProtoAuthenticatorOwn block (sp + $ucSpOff) .full u.auth ∗ ptsToU64 (sp + $epSpOff) .full u.epoch) ⊢ $OptUcOwn block (sp + $ucSpOff) .full (some u) := by
              dsimp only [$OptUcOwn:ident, $UcOwn:ident]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left huc_bd (by sep_perm)
            sym_steps; sym_branch hbr_au
            · have hau_n := hw_auth.mp hbr_au
              have hbs_u : bsU1 = bsV ++ encodeOptMessage $ucEncRaw 1#32 (some u) := by rw [← hbsU1_def, ← hbsU0_def, huc_msg, hau_n]; simp [encodeOptMessage, List.append_assoc]
              exact reaches_perm_from_2nd (hF2Enc _ (encodeSavedRegs_step hsA (hsp := hspA2.symm)) rfl rfl rfl) (by rw [huc, hbs_u]; sep_rw [hpackUc]; sep_perm)
            · cases hau : u.auth with
              | none => exact False.elim (Bool.eq_false_iff.mp hbr_au (hw_auth.mpr hau))
              | some a =>
                have _hv_au := hno_ven2 encSub2434Atom.id $callAuth2; sym_steps to $callAuth2
                dsimp only [OptProtoAuthenticatorOwn]; (conv in regsOwn _ => try simp only [BitVec.add_assoc, BitVec.reduceAdd])
                have _hfit_au : bsU1.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length ≤ cap := by
                  rw [← hbsU1_def, ← hbsU0_def, ← hbsV_def]; rw [hch_eq, huc, huc_msg, hau] at hfit; simp [encodeOptMessage, List.length_append] at hfit ⊢; omega
                sym_call (liftAtomOk encSub2434Atom 0x2434 (msg_enc_authenticator_cap_atom_ok block (sp + $ucSpOff) (sp + 0x590#64) bufPtr .full a cap bsU1 hpl hctx))
                have hbs_u : bsU1 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a = bsV ++ encodeOptMessage $ucEncRaw 1#32 (some u) := by
                  rw [← hbsU1_def, ← hbsU0_def, huc_msg, hau]; simp [encodeOptMessage, List.append_assoc]
                rw [hau] at hpackUc; dsimp only [OptProtoAuthenticatorOwn] at hpackUc
                exact reaches_perm_from_2nd (hF2Enc _ (encodeSavedRegs_post_call hsA hcs) rfl rfl rfl) (by rw [huc, hbs_u]; sep_rw [hpackUc]; sep_perm)
    intro rF hsF hx20F hx24F hx25F; generalize hbsU_def : bsV ++ encodeOptMessage $ucEncRaw 1#32 uc = bsU; have hspF : rF.sp = sp := hsF.1
    (conv in regsOwn rF => rw [show rF = { rF with sp := sp, x20 := sp + 0x1260#64, x24 := wF2, x25 := rb.x25 } by cases rF; subst hspF hx20F hx24F hx25F; rfl])
    sym_steps; sym_branch hbr_f2e
    · have hf2_n := hwF2_iff.mp hbr_f2e
      refine exit_subAtom 0x184c#64 (by dsimp only [pl2]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]); (try rfl)) ?_
      have hbs_fin : bsU = bsHdr ++ V1State.InnerState.encode ($innerCtor ⟨uc, f2⟩) := by rw [← hbsU_def, ← hbsV_def, hch_eq, hf2_n]; simp [encodeOptMessage, List.append_assoc]
      exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hsF (hsp := hspF.symm)) rfl) (by rw [hbs_fin]; sep_rw [hcloseV1]; sep_perm)
    · cases hf2 : f2 with
      | none => exact False.elim (Bool.eq_false_iff.mp hbr_f2e (hwF2_iff.mpr hf2))
      | some p2 =>
        sym_steps 2; refine exit_subAtom $tailOff (by dsimp only [pl2]; rw [shiftAtomPl_atomAddr_self]; (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); (try rfl)) ?_; dsimp only [$OptF2Own:ident]
        have hfit_p2 : bsU.length + (encodeMessage $f2EncRaw 2#32 p2).length ≤ cap := by
          rw [← hbsU_def, ← hbsV_def]; rw [hch_eq, hf2] at hfit; simp only [encodeOptMessage, List.length_append, List.length_singleton] at hfit ⊢; omega
        refine reaches_perm_from_2nd ($tailThm (block := block) (bufPtr := bufPtr) (msgPtr := sp + 0x12e8#64) p2 bsU
          (ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ $OptUcOwn block (sp + $ucSpOff) .full uc ∗ v1Shell)
          hpl hctx (encodeSavedRegs_step hsF (hsp := hspF.symm)) rfl rfl hsp0_al hsp0_bnd hstack hfit_p2
          fun rEnd hsEnd hx25End => reaches_perm_from_2nd (hk rEnd hsEnd hx25End) ?_) (by sep_perm)
        have hbs_fin : bsU ++ encodeMessage $f2EncRaw 2#32 p2 = bsHdr ++ V1State.InnerState.encode ($innerCtor ⟨uc, f2⟩) := by
          rw [← hbsU_def, ← hbsV_def, hch_eq, hf2]; simp [encodeOptMessage, List.append_assoc]
        rw [hbs_fin]; rw [hf2]; rw [hf2] at hcloseV1; dsimp only [$OptF2Own:ident, sp] at hcloseV1 ⊢; sep_rw [hcloseV1]; sep_perm)

set_option maxHeartbeats 400000 in
theorem v1_enc_no_header_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rArm : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat} (v : V1State.Chunked.NoHeaderReceived) (bsHdr : List (BitVec 8)) (frame : SepProp)
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rArm sretPtr)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : 176 ≤ calleeStack)
    (hcap31 : cap < 2 ^ 31) (hfit : bsHdr.length + (V1State.InnerState.encode (.noHeaderReceived v)).length ≤ cap) :
    V1ArmEncodeOk onExit pl ctx block rb0 rb rArm sretPtr bufPtr cap calleeStack 0x2218#64 (.noHeaderReceived v) bsHdr frame post :=
  prove_v1_enc_reord_2field V1State.InnerState.noHeaderReceived, 6#32, 50#8, 0x8000000000000005#64, 0x3ac, 0x3b8, 0x3e0, 0x2434#64, 0x2464#64, 0x000, 0x004, 0x02c,
    0x030, 0x038, 0x040, 0x068, 0x2b4, 0x2b8, 0x2c0, 0x2cc, 0x2dc, 0x2f8, 0x300, 0x308, 0x318, 0x334, 0x338, 0x348, 0x34c, 0x2bcc#64, step_tail_polyDec2_2bcc,
    ChunkedNoHeaderReceivedPBOwn, V1State.Chunked.NoHeaderReceived.encodeRaw, 0x1348#64, 120, 0x60,
    0x1310#64, 0x1340#64, OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn, reaches_peek_optUcNoHdr_word0, enc_len_uc_no_header_recv_ok,
    V1State.Unchunked.NoHeaderReceived.encodeRaw, V1State.Unchunked.NoHeaderReceived.encodedLen,
    OptPolyDecoderPBOwn, reaches_peek_optPolyDec_word0, enc_len_poly_decoder_ok, PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen

set_option maxHeartbeats 400000 in
theorem v1_enc_ct2_sampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rArm : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat} (v : V1State.Chunked.Ct2Sampled) (bsHdr : List (BitVec 8)) (frame : SepProp)
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rArm sretPtr)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : 176 ≤ calleeStack)
    (hcap31 : cap < 2 ^ 31) (hfit : bsHdr.length + (V1State.InnerState.encode (.ct2Sampled v)).length ≤ cap) :
    V1ArmEncodeOk onExit pl ctx block rb0 rb rArm sretPtr bufPtr cap calleeStack 0x22c4#64 (.ct2Sampled v) bsHdr frame post :=
  prove_v1_enc_reord_2field V1State.InnerState.ct2Sampled, 11#32, 90#8, 0x800000000000000a#64, 0x458, 0x464, 0x48c, 0x24a4#64, 0x24d4#64, 0x070, 0x074, 0x09c,
    0x0a0, 0x0a8, 0x0b0, 0x0d8, 0x360, 0x364, 0x36c, 0x378, 0x388, 0x3a4, 0x3ac, 0x3b4, 0x3c4, 0x3e0, 0x3e4, 0x3f4, 0x3f8, 0x2de8#64, step_tail_polyEnc_2de8,
    ChunkedCt2SampledPBOwn, V1State.Chunked.Ct2Sampled.encodeRaw, 0x1358#64, 104, 0x70,
    0x1320#64, 0x1350#64, OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn, reaches_peek_optUcCt2Sent_word0, enc_len_uc_ct2_sent_ok,
    V1State.Unchunked.Ct2Sent.encodeRaw, V1State.Unchunked.Ct2Sent.encodedLen,
    OptPolyEncoderPBOwn, reaches_peek_optPolyEnc_word0, enc_len_poly_encoder_ok, PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen

end LibsignalBinary.Proofs.Cli.SpqrSendStateEncode3
