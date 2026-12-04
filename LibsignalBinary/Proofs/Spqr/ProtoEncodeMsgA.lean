/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase

/-!
# SPQR v1.6.0 `prost::encoding::message::encode` Leaf A (`LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA`)

Proves `0-sorry` pre-reserved `AbiCallOk` contracts for `ChainParams::encode`,
`Authenticator::encode`, and `EpochDirection::encode` in `LibsignalBinary`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs emp ptsTo ptsToU32
  ptsToUninit Reaches StackBelow regsOwn sepConj_mono_right sepExists_intro pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_uninit_sym_ok)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ProtoAuthenticator AuthenticatorPB
  EpochDirectionPB)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType encodeVarint encodeKey encodeUint32Field
  encodeBytesField encodeMessage)
open CryptoVerification.SpqrV1.ProtoRepr (u32VarintFieldEncodedLen bytesFieldEncodedLen
  authenticatorPBEncodedLen epochDirectionPBEncodedLen
  authenticatorPBEncodedLen_eq_proto epochDirectionPBEncodedLen_eq_proto)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ProtoAuthenticatorOwn EpochDirectionPBOwn
  reaches_pull_pure_4 reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (msgEncChainParamsAtom msgEncAuthenticatorAtom
  msgEncEpochDirectionAtom veneer_none_of_all ProtoEncodePlacement ProtoEncodeCodeCtx
  reaches_pull_exists_4 SpqrByteVecCapOwn uninit_split_at
  prostMsgEncodeChainParamsCapSpec prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (encodeVarint_len_pos bv64_cap_ne_len
  prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (ubfm_eq_true
  countLeadingZeros64_bitvec_eq_clz orr_tag_w_eq hw_u32_field_len_64 bv64_ofNat_add
  hw_bytes_field_len list_nil_of_bv64_len_eq_zero bv64_rem_lt_false adds_hs_false adds_lo_false
  bv64_dst_bound bv64_len_toNat encodeKey_1_varint encodeKey_1_lenDelim encodeKey_2_lenDelim
  encodeKey_3_lenDelim encodeUint32Field_zero encodeUint32Field_ne_zero encodeBytesField_nil
  bytesField_split ctx_encode_varint ctx_msg_enc_auth ctx_msg_enc_dir VecCapFacts VecHdrFacts
  reaches_pull_pure_4_left reaches_extract_vecCapFacts spqrByteVecCapOwn_drop_pure
  spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice VecBody vecBody_of_pos TwoVecFrame
  twoVec_pack reaches_unpack_twoVec StackFrame64 SavedRegs64 savedRegs64_step savedRegs64_norm
  MsgPost112)

/-! ## 1. `Authenticator::encode` Private Stage Helpers -/

private theorem uninit_len_toNat {p : BitVec 64} {fbs : List (BitVec 8)} {c : Nat}
    (hle : fbs.length ≤ c) (hc : c < 2 ^ 63) :
    ptsToUninit p fbs.length = ptsToUninit p (BitVec.ofNat 64 fbs.length).toNat := by
  rw [bv64_len_toNat hle hc]

private theorem reaches_swap2_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {X Y ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post) (hperm : (X ∗ Y ∗ rest) ⊢ Q_rest) :
    Reaches onExit pc (X ∗ Y ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (Entails.trans (by sep_perm : (X ∗ Y ∗ ctx ∗ regsOwn r ∗ rest) ⊢
    ctx ∗ regsOwn r ∗ (X ∗ Y ∗ rest)) (sepConj_mono_right _ (sepConj_mono_right _ hperm))) h

private abbrev authPre (a : AuthenticatorPB) : List (BitVec 8) :=
  encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length) ++
    ProtoAuthenticator.encodeRaw a

private theorem auth_pack (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac) (cap1 cap2 : Nat) (a : AuthenticatorPB)
    (hmsg48 : msgPtr.toNat + 48 ≤ 2 ^ 64) (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 a.rootKey)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 a.macKey) :
    TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ⊢
      ProtoAuthenticatorOwn block msgPtr dq a :=
  pure_sepConj_intro_left hmsg48
    (twoVec_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey hp1 hp2)

section AuthStages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {block : BitVec 64 → Nat → SepProp} {msgPtr vecPtr bufPtr : BitVec 64}
  (bufPtr1 bufPtr2 : BitVec 64) {dq : Dfrac} (cap1 cap2 : Nat) {cap : Nat}
  {a : AuthenticatorPB} {outFull : List (BitVec 8)} {rb : MachineRegs}
  (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
  (hvf : VecCapFacts vecPtr bufPtr cap) (hmsg48 : msgPtr.toNat + 48 ≤ 2 ^ 64)
  (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 a.rootKey)
  (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 a.macKey)
  (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
  (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
include hsp hsp_bound hvf hmsg48 hp1 hp2 hpl hsym_memcpy hctx hmemcpy

private theorem auth_at_100 (curBs : List (BitVec 8)) {rCur : MachineRegs}
    (hfit_m : curBs.length + (encodeBytesField 2#32 a.macKey).length ≤ cap)
    (hout : curBs ++ encodeBytesField 2#32 a.macKey = outFull)
    (hs : SavedRegs64 rb rCur) (hx19 : rCur.x19 = vecPtr)
    (hx20 : rCur.x20 = BitVec.ofNat 64 a.macKey.length) (hx21 : rCur.x21 = msgPtr) :
    Reaches onExit (pl.atomAddr msgEncAuthenticatorAtom.id + 0x100#64)
      (ctx ∗ regsOwn rCur ∗
        ((StackFrame64 rb ∗ TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey) ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap curBs))
      (MsgPost112 (ProtoAuthenticatorOwn block msgPtr dq a) vecPtr bufPtr cap outFull rb) := by
  have hcode := ctx_msg_enc_auth hctx; have hvarint := ctx_encode_varint hctx
  have hv134 := veneer_none_of_all hpl.ven_msg_enc_auth (off := 0x134)
  have hv15c := veneer_none_of_all hpl.ven_msg_enc_auth (off := 0x15c); have hsp_cur := hs.1
  rcases id hvf with ⟨hv24, hc63, hbne, hbbd⟩; rcases id hp2 with ⟨hm2_24, hm2_le, hm2_63, hm2_ne, hm2_bd⟩
  have hrcur : rCur = { rCur with x19 := vecPtr, x20 := BitVec.ofNat 64 a.macKey.length,
                                  x21 := msgPtr, sp := rb.sp - 64#64 } := by
    cases rCur; dsimp at hx19 hx20 hx21 hsp_cur; subst hx19 hx20 hx21 hsp_cur; rfl
  conv => arg 3; arg 2; arg 1; rw [hrcur]
  sym_branch hbr_m
  · have hm_nil : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_m)
    rw [hm_nil, encodeBytesField_nil, List.append_nil] at hout; subst hout
    sep_rw [auth_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a hmsg48 hp1 hp2]
    dsimp only [StackFrame64, MsgPost112]; sym_steps; sym_stack_free; have _ := hs.2; sym_ret
  · have hm_ne : a.macKey ≠ [] := by intro h; simp [h] at hbr_m
    rcases bytesField_split encodeKey_2_lenDelim hm_ne (curBs := curBs) (rem := 0) (cap := cap)
      (by omega) with ⟨hm_pos, henc_m, hfit_s⟩
    sep_rw [spqrByteVecCapOwn_drop_pure cap curBs (by omega)]
    dsimp only [StackFrame64, TwoVecFrame, MsgPost112]; sym_steps; sym_branch hcap_eq
    · exfalso; exact bv64_cap_ne_len (by omega) hc63 hcap_eq
    · rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]; sym_steps
      sep_rw [spqrByteVecCapOwn_close_byte curBs 0x12#8 hvf (by omega)]
      sym_call (prost_encode_varint_cap_atom_ok (BitVec.ofNat 64 a.macKey.length)
        vecPtr bufPtr cap (curBs ++ [0x12#8]) hvarint)
      have hs1 : SavedRegs64 rb { rCur with sp := rb.sp - 64#64, simd := rb_ret.simd } :=
        savedRegs64_norm hs hcs
      let midBs := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 a.macKey.length)
      have hmid_len : midBs.length =
          curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 a.macKey.length)).length := by
        dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
      sep_rw [spqrByteVecCapOwn_drop_pure cap midBs (by omega)]
      have hbody2 := vecBody_of_pos block bufPtr2 dq cap2 a.macKey hm_pos hm2_le
      rw [hbody2]; sym_steps; sym_branch hhi
      · exfalso; exact bv64_rem_lt_false (used := midBs.length) (n := a.macKey.length)
          (by omega) hc63 (by simpa using hhi)
      · rw [uninit_split_at bufPtr midBs.length a.macKey.length cap (by omega) hbbd]; sym_steps
        have hlen_nat := bv64_len_toNat hm2_le hm2_63
        have _ := bv64_dst_bound (used := midBs.length) hm_pos (by omega) hc63 hbbd
        have _ : bufPtr2.toNat + (BitVec.ofNat 64 a.macKey.length).toNat ≤ 2 ^ 64 := by rw [hlen_nat]; omega
        rw [uninit_len_toNat hm2_le hm2_63]; sym_call (memcpy_uninit_sym_ok dq a.macKey hsym_memcpy)
        have hs2 : SavedRegs64 rb { rCur with sp := rb.sp - 64#64, simd := rb_ret.simd } := savedRegs64_norm hs1 hcs
        sym_steps
        sep_rw [spqrByteVecCapOwn_close_slice midBs a.macKey (by omega) hvf (by omega)]
        sep_rw [Entails.of_eq hbody2.symm]
        have hpack := auth_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a hmsg48 hp1 hp2
        dsimp only [TwoVecFrame] at hpack; sep_rw [hpack]
        have hout_eq : (midBs ++ a.macKey) = outFull := by simp only [midBs, henc_m, List.append_assoc] at hout ⊢; exact hout
        rw [hout_eq]; sym_stack_free; have _ := hs2.2; sym_ret

private theorem auth_at_90 (bs1 : List (BitVec 8)) {rCur : MachineRegs}
    (hfit_rem : bs1.length + (authPre a).length ≤ cap) (hout : bs1 ++ authPre a = outFull)
    (hs : SavedRegs64 rb rCur)
    (hx0 : rCur.x0 = BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)
    (hx19 : rCur.x19 = vecPtr) (hx20 : rCur.x20 = BitVec.ofNat 64 a.macKey.length)
    (hx21 : rCur.x21 = msgPtr) (hx22 : rCur.x22 = BitVec.ofNat 64 a.rootKey.length) :
    Reaches onExit (pl.atomAddr msgEncAuthenticatorAtom.id + 0x90#64)
      (ctx ∗ regsOwn rCur ∗
        ((StackFrame64 rb ∗ TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey) ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap bs1))
      (MsgPost112 (ProtoAuthenticatorOwn block msgPtr dq a) vecPtr bufPtr cap outFull rb) := by
  have hcode := ctx_msg_enc_auth hctx; have hvarint := ctx_encode_varint hctx
  have hv94 := veneer_none_of_all hpl.ven_msg_enc_auth (off := 0x94)
  have hvcc := veneer_none_of_all hpl.ven_msg_enc_auth (off := 0xcc)
  have hvf4 := veneer_none_of_all hpl.ven_msg_enc_auth (off := 0xf4); have hsp_cur := hs.1
  rcases id hvf with ⟨hv24, hc63, hbne, hbbd⟩; rcases id hp1 with ⟨hm1_24, hm1_le, hm1_63, hm1_ne, hm1_bd⟩
  have hfit_v : bs1.length +
      (encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)).length +
      (ProtoAuthenticator.encodeRaw a).length ≤ cap := by simp only [authPre, List.length_append] at hfit_rem; omega
  have hrcur : rCur = { rCur with
      x0 := BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length, x19 := vecPtr,
      x20 := BitVec.ofNat 64 a.macKey.length, x21 := msgPtr,
      x22 := BitVec.ofNat 64 a.rootKey.length, sp := rb.sp - 64#64 } := by
    cases rCur; dsimp at hx0 hx19 hx20 hx21 hx22 hsp_cur; subst hx0 hx19 hx20 hx21 hx22 hsp_cur; rfl
  (conv => arg 3; arg 2; arg 1; rw [hrcur]); dsimp only [StackFrame64, TwoVecFrame, MsgPost112]; sym_steps
  sym_call (prost_encode_varint_cap_atom_ok
    (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length) vecPtr bufPtr cap bs1 hvarint)
  have hs0 : SavedRegs64 rb { rCur with sp := rb.sp - 64#64, simd := rb_ret.simd } := savedRegs64_norm hs hcs
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)
  have hbs2_len : bs2.length =
      bs1.length + (encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)).length := List.length_append
  have hraw_def : ProtoAuthenticator.encodeRaw a =
      encodeBytesField 1#32 a.rootKey ++ encodeBytesField 2#32 a.macKey := rfl
  sym_branch hbr_r
  · have hr_nil : a.rootKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_r)
    have hraw_r0 : ProtoAuthenticator.encodeRaw a = encodeBytesField 2#32 a.macKey := by
      rw [hraw_def, hr_nil, encodeBytesField_nil, List.nil_append]
    refine reaches_perm_from_2nd (auth_at_100 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hmsg48
      hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs2 (by rw [hbs2_len, ← hraw_r0]; exact hfit_v)
      (by dsimp only [bs2]; rw [List.append_assoc, ← hraw_r0]; exact hout)
      (savedRegs64_step hs0) rfl rfl rfl) ?_
    dsimp only [StackFrame64, TwoVecFrame, VecBody, bs2]; sep_perm
  · have hr_ne : a.rootKey ≠ [] := by intro h; simp [h] at hbr_r
    have hraw_len : (ProtoAuthenticator.encodeRaw a).length =
        (encodeBytesField 1#32 a.rootKey).length + (encodeBytesField 2#32 a.macKey).length := by
      rw [hraw_def, List.length_append]
    rcases bytesField_split encodeKey_1_lenDelim hr_ne (curBs := bs2)
        (rem := (encodeBytesField 2#32 a.macKey).length) (cap := cap) (by omega) with
      ⟨hr_pos, henc_r, hfit_s⟩
    sep_rw [spqrByteVecCapOwn_drop_pure cap bs2 (by omega)]; sym_steps; sym_branch hcap_eq
    · exfalso; exact bv64_cap_ne_len (by omega) hc63 hcap_eq
    · rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hbbd]; sym_steps
      sep_rw [spqrByteVecCapOwn_close_byte bs2 0x0a#8 hvf (by omega)]
      sym_call (prost_encode_varint_cap_atom_ok (BitVec.ofNat 64 a.rootKey.length)
        vecPtr bufPtr cap (bs2 ++ [0x0a#8]) hvarint)
      have hs1 : SavedRegs64 rb { rCur with sp := rb.sp - 64#64, simd := rb_ret.simd } := savedRegs64_norm hs0 hcs
      let midBs := (bs2 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 a.rootKey.length)
      have hmid_len : midBs.length =
          bs2.length + 1 + (encodeVarint (BitVec.ofNat 64 a.rootKey.length)).length := by
        dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
      sep_rw [spqrByteVecCapOwn_drop_pure cap midBs (by omega)]
      have hbody1 := vecBody_of_pos block bufPtr1 dq cap1 a.rootKey hr_pos hm1_le
      rw [hbody1]; sym_steps; sym_branch hhi
      · exfalso; exact bv64_rem_lt_false (used := midBs.length) (n := a.rootKey.length)
          (by omega) hc63 (by simpa using hhi)
      · rw [uninit_split_at bufPtr midBs.length a.rootKey.length cap (by omega) hbbd]; sym_steps
        have hlen_nat := bv64_len_toNat hm1_le hm1_63
        have _ := bv64_dst_bound (used := midBs.length) hr_pos (by omega) hc63 hbbd
        have _ : bufPtr1.toNat + (BitVec.ofNat 64 a.rootKey.length).toNat ≤ 2 ^ 64 := by rw [hlen_nat]; omega
        rw [uninit_len_toNat hm1_le hm1_63]; sym_call (memcpy_uninit_sym_ok dq a.rootKey hsym_memcpy)
        have hs2 : SavedRegs64 rb { rCur with sp := rb.sp - 64#64, simd := rb_ret.simd } := savedRegs64_norm hs1 hcs
        sym_steps
        sep_rw [spqrByteVecCapOwn_close_slice midBs a.rootKey (by omega) hvf (by omega)]
        sep_rw [Entails.of_eq hbody1.symm]
        let bsAfterR := midBs ++ a.rootKey
        have hout_after : bsAfterR ++ encodeBytesField 2#32 a.macKey = outFull := by
          simp only [bsAfterR, midBs, bs2, authPre, hraw_def, henc_r, List.append_assoc] at hout ⊢; exact hout
        refine reaches_swap2_front (auth_at_100 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hmsg48
          hp1 hp2 hpl hsym_memcpy hctx hmemcpy bsAfterR
          (by dsimp only [bsAfterR]; rw [List.length_append, hmid_len]; omega)
          hout_after (savedRegs64_step hs2) rfl rfl rfl) ?_
        dsimp only [StackFrame64, TwoVecFrame, VecBody, bsAfterR, midBs, bs2]; sep_perm
end AuthStages

/-! ## 2. `EpochDirection::encode` Private Stage Helpers -/

private abbrev dirPre (ed : EpochDirectionPB) : List (BitVec 8) :=
  encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length) ++
    EpochDirectionPB.encodeRaw ed

private abbrev DirMsgFrame (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac)
    (cap1 cap2 : Nat) (ed : EpochDirectionPB) (pad : List (BitVec 8)) : SepProp :=
  TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed.next ed.prev ∗
  ptsToU32 (msgPtr + 48#64) dq ed.ctr ∗ ptsTo (msgPtr + 52#64) dq pad

private theorem dir_pack (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac)
    (cap1 cap2 : Nat) (ed : EpochDirectionPB) (pad : List (BitVec 8))
    (hpad : msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 ed.next)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 ed.prev) :
    DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ⊢
      EpochDirectionPBOwn block msgPtr dq ed := by
  unfold DirMsgFrame EpochDirectionPBOwn
  refine Entails.trans ?_ (sepExists_intro _ pad)
  sep_rw [twoVec_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed.next ed.prev hp1 hp2]
  exact pure_sepConj_intro_left hpad (by sep_perm)

section DirStages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {block : BitVec 64 → Nat → SepProp} {msgPtr vecPtr bufPtr : BitVec 64}
  (bufPtr1 bufPtr2 : BitVec 64) {dq : Dfrac} (cap1 cap2 : Nat) {cap : Nat}
  {ed : EpochDirectionPB} {pad outFull : List (BitVec 8)} {rb : MachineRegs}
  (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
  (hvf : VecCapFacts vecPtr bufPtr cap) (hpad : msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4)
  (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 ed.next)
  (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 ed.prev)
  (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
  (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
include hsp hsp_bound hvf hpad hp1 hp2 hpl hsym_memcpy hctx hmemcpy

private theorem dir_at_148 (curBs : List (BitVec 8)) {rCur : MachineRegs}
    (hfit_p : curBs.length + (encodeBytesField 3#32 ed.prev).length ≤ cap)
    (hout : curBs ++ encodeBytesField 3#32 ed.prev = outFull)
    (hs : SavedRegs64 rb rCur) (hx19 : rCur.x19 = vecPtr)
    (hx20 : rCur.x20 = BitVec.ofNat 64 ed.prev.length) (hx21 : rCur.x21 = msgPtr) :
    Reaches onExit (pl.atomAddr msgEncEpochDirectionAtom.id + 0x148#64)
      (ctx ∗ regsOwn rCur ∗
        ((StackFrame64 rb ∗ DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad) ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap curBs))
      (MsgPost112 (EpochDirectionPBOwn block msgPtr dq ed) vecPtr bufPtr cap outFull rb) := by
  have hcode := ctx_msg_enc_dir hctx; have hvarint := ctx_encode_varint hctx
  have hv17c := veneer_none_of_all hpl.ven_msg_enc_dir (off := 0x17c)
  have hv1a4 := veneer_none_of_all hpl.ven_msg_enc_dir (off := 0x1a4); have hsp_cur := hs.1
  rcases id hvf with ⟨hv24, hc63, hbne, hbbd⟩; rcases id hp2 with ⟨hm2_24, hm2_le, hm2_63, hm2_ne, hm2_bd⟩
  have hrcur : rCur = { rCur with x19 := vecPtr, x20 := BitVec.ofNat 64 ed.prev.length,
                                  x21 := msgPtr, sp := rb.sp - 64#64 } := by
    cases rCur; dsimp at hx19 hx20 hx21 hsp_cur; subst hx19 hx20 hx21 hsp_cur; rfl
  conv => arg 3; arg 2; arg 1; rw [hrcur]
  sym_branch hbr_p
  · have hp_nil : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_p)
    rw [hp_nil, encodeBytesField_nil, List.append_nil] at hout; subst hout
    sep_rw [dir_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad hpad hp1 hp2]
    dsimp only [StackFrame64, MsgPost112]; sym_steps; sym_stack_free; have _ := hs.2; sym_ret
  · have hp_ne : ed.prev ≠ [] := by intro h; simp [h] at hbr_p
    rcases bytesField_split encodeKey_3_lenDelim hp_ne (curBs := curBs) (rem := 0) (cap := cap)
      (by omega) with ⟨hp_pos, henc_p, hfit_s⟩
    sep_rw [spqrByteVecCapOwn_drop_pure cap curBs (by omega)]
    dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, MsgPost112]; sym_steps; sym_branch hcap_eq
    · exfalso; exact bv64_cap_ne_len (by omega) hc63 hcap_eq
    · rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]; sym_steps
      sep_rw [spqrByteVecCapOwn_close_byte curBs 0x1a#8 hvf (by omega)]
      sym_call (prost_encode_varint_cap_atom_ok (BitVec.ofNat 64 ed.prev.length)
        vecPtr bufPtr cap (curBs ++ [0x1a#8]) hvarint)
      have hs1 : SavedRegs64 rb { rCur with sp := rb.sp - 64#64, simd := rb_ret.simd } :=
        savedRegs64_norm hs hcs
      let midBs := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 ed.prev.length)
      have hmid_len : midBs.length =
          curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 ed.prev.length)).length := by
        dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
      sep_rw [spqrByteVecCapOwn_drop_pure cap midBs (by omega)]
      have hbody2 := vecBody_of_pos block bufPtr2 dq cap2 ed.prev hp_pos hm2_le
      rw [hbody2]; sym_steps; sym_branch hhi
      · exfalso; exact bv64_rem_lt_false (used := midBs.length) (n := ed.prev.length)
          (by omega) hc63 (by simpa using hhi)
      · rw [uninit_split_at bufPtr midBs.length ed.prev.length cap (by omega) hbbd]; sym_steps
        have hlen_nat := bv64_len_toNat hm2_le hm2_63
        have _ := bv64_dst_bound (used := midBs.length) hp_pos (by omega) hc63 hbbd
        have _ : bufPtr2.toNat + (BitVec.ofNat 64 ed.prev.length).toNat ≤ 2 ^ 64 := by rw [hlen_nat]; omega
        rw [uninit_len_toNat hm2_le hm2_63]; sym_call (memcpy_uninit_sym_ok dq ed.prev hsym_memcpy)
        have hs2 : SavedRegs64 rb { rCur with sp := rb.sp - 64#64, simd := rb_ret.simd } := savedRegs64_norm hs1 hcs
        sym_steps
        sep_rw [spqrByteVecCapOwn_close_slice midBs ed.prev (by omega) hvf (by omega)]
        sep_rw [Entails.of_eq hbody2.symm]
        have hpack := dir_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad hpad hp1 hp2
        dsimp only [DirMsgFrame, TwoVecFrame] at hpack; sep_rw [hpack]
        have hout_eq : (midBs ++ ed.prev) = outFull := by simp only [midBs, henc_p, List.append_assoc] at hout ⊢; exact hout
        rw [hout_eq]; sym_stack_free; have _ := hs2.2; sym_ret

private theorem dir_at_e0 (curBs : List (BitVec 8)) {rCur : MachineRegs}
    (hfit_np : curBs.length + (encodeBytesField 2#32 ed.next).length +
      (encodeBytesField 3#32 ed.prev).length ≤ cap)
    (hout : curBs ++ encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev = outFull)
    (hs : SavedRegs64 rb rCur) (hx19 : rCur.x19 = vecPtr)
    (hx20 : rCur.x20 = BitVec.ofNat 64 ed.prev.length) (hx21 : rCur.x21 = msgPtr)
    (hx22 : rCur.x22 = BitVec.ofNat 64 ed.next.length) :
    Reaches onExit (pl.atomAddr msgEncEpochDirectionAtom.id + 0xe0#64)
      (ctx ∗ regsOwn rCur ∗
        ((StackFrame64 rb ∗ DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad) ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap curBs))
      (MsgPost112 (EpochDirectionPBOwn block msgPtr dq ed) vecPtr bufPtr cap outFull rb) := by
  have hcode := ctx_msg_enc_dir hctx; have hvarint := ctx_encode_varint hctx
  have hv114 := veneer_none_of_all hpl.ven_msg_enc_dir (off := 0x114)
  have hv13c := veneer_none_of_all hpl.ven_msg_enc_dir (off := 0x13c); have hsp_cur := hs.1
  rcases id hvf with ⟨hv24, hc63, hbne, hbbd⟩; rcases id hp1 with ⟨hm1_24, hm1_le, hm1_63, hm1_ne, hm1_bd⟩
  have hrcur : rCur = { rCur with
      x19 := vecPtr, x20 := BitVec.ofNat 64 ed.prev.length, x21 := msgPtr,
      x22 := BitVec.ofNat 64 ed.next.length, sp := rb.sp - 64#64 } := by
    cases rCur; dsimp at hx19 hx20 hx21 hx22 hsp_cur; subst hx19 hx20 hx21 hx22 hsp_cur; rfl
  (conv => arg 3; arg 2; arg 1; rw [hrcur]); sym_branch hbr_n
  · have hn_nil : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_n)
    refine reaches_perm_from_2nd (dir_at_148 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
      hp1 hp2 hpl hsym_memcpy hctx hmemcpy curBs
      (by rw [hn_nil, encodeBytesField_nil] at hfit_np; simpa using hfit_np)
      (by rw [hn_nil, encodeBytesField_nil, List.append_nil] at hout; exact hout)
      (savedRegs64_step hs) rfl rfl rfl) ?_
    dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody]; sep_perm
  · have hn_ne : ed.next ≠ [] := by intro h; simp [h] at hbr_n
    rcases bytesField_split encodeKey_2_lenDelim hn_ne hfit_np with ⟨hn_pos, henc_n, hfit_s⟩
    sep_rw [spqrByteVecCapOwn_drop_pure cap curBs (by omega)]
    dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, MsgPost112]; sym_steps; sym_branch hcap_eq
    · exfalso; exact bv64_cap_ne_len (by omega) hc63 hcap_eq
    · rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]; sym_steps
      sep_rw [spqrByteVecCapOwn_close_byte curBs 0x12#8 hvf (by omega)]
      sym_call (prost_encode_varint_cap_atom_ok (BitVec.ofNat 64 ed.next.length)
        vecPtr bufPtr cap (curBs ++ [0x12#8]) hvarint)
      have hs1 : SavedRegs64 rb { rCur with sp := rb.sp - 64#64, simd := rb_ret.simd } := savedRegs64_norm hs hcs
      let midBs := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 ed.next.length)
      have hmid_len : midBs.length =
          curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 ed.next.length)).length := by
        dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
      sep_rw [spqrByteVecCapOwn_drop_pure cap midBs (by omega)]
      have hbody1 := vecBody_of_pos block bufPtr1 dq cap1 ed.next hn_pos hm1_le
      rw [hbody1]; sym_steps; sym_branch hhi
      · exfalso; exact bv64_rem_lt_false (used := midBs.length) (n := ed.next.length)
          (by omega) hc63 (by simpa using hhi)
      · rw [uninit_split_at bufPtr midBs.length ed.next.length cap (by omega) hbbd]; sym_steps
        have hlen_nat := bv64_len_toNat hm1_le hm1_63
        have _ := bv64_dst_bound (used := midBs.length) hn_pos (by omega) hc63 hbbd
        have _ : bufPtr1.toNat + (BitVec.ofNat 64 ed.next.length).toNat ≤ 2 ^ 64 := by rw [hlen_nat]; omega
        rw [uninit_len_toNat hm1_le hm1_63]; sym_call (memcpy_uninit_sym_ok dq ed.next hsym_memcpy)
        have hs2 : SavedRegs64 rb { rCur with sp := rb.sp - 64#64, simd := rb_ret.simd } := savedRegs64_norm hs1 hcs
        sym_steps
        sep_rw [spqrByteVecCapOwn_close_slice midBs ed.next (by omega) hvf (by omega)]
        sep_rw [Entails.of_eq hbody1.symm]
        let bsAfterN := midBs ++ ed.next
        have hout_after : bsAfterN ++ encodeBytesField 3#32 ed.prev = outFull := by
          simp only [bsAfterN, midBs, henc_n, List.append_assoc] at hout ⊢; exact hout
        refine reaches_swap2_front (dir_at_148 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
          hp1 hp2 hpl hsym_memcpy hctx hmemcpy bsAfterN
          (by dsimp only [bsAfterN]; rw [List.length_append, hmid_len]; omega)
          hout_after (savedRegs64_step hs2) rfl rfl rfl) ?_
        dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody, bsAfterN, midBs]; sep_perm

private theorem dir_at_a4 (bs1 : List (BitVec 8)) {rCur : MachineRegs}
    (hfit_rem : bs1.length + (dirPre ed).length ≤ cap) (hout : bs1 ++ dirPre ed = outFull)
    (hs : SavedRegs64 rb rCur)
    (hx0 : rCur.x0 = BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)
    (hx19 : rCur.x19 = vecPtr) (hx20 : rCur.x20 = BitVec.ofNat 64 ed.prev.length)
    (hx21 : rCur.x21 = msgPtr) (hx22 : rCur.x22 = BitVec.ofNat 64 ed.next.length)
    (hx23 : rCur.x23 = ed.ctr.zeroExtend 64) :
    Reaches onExit (pl.atomAddr msgEncEpochDirectionAtom.id + 0xa4#64)
      (ctx ∗ regsOwn rCur ∗
        ((StackFrame64 rb ∗ DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad) ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap bs1))
      (MsgPost112 (EpochDirectionPBOwn block msgPtr dq ed) vecPtr bufPtr cap outFull rb) := by
  have hcode := ctx_msg_enc_dir hctx; have hvarint := ctx_encode_varint hctx
  have hva8 := veneer_none_of_all hpl.ven_msg_enc_dir (off := 0xa8)
  have hvdc := veneer_none_of_all hpl.ven_msg_enc_dir (off := 0xdc); have hsp_cur := hs.1
  rcases id hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hfit_v : bs1.length +
      (encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)).length +
      (EpochDirectionPB.encodeRaw ed).length ≤ cap := by simp only [dirPre, List.length_append] at hfit_rem; omega
  have hrcur : rCur = { rCur with
      x0 := BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length, x19 := vecPtr,
      x20 := BitVec.ofNat 64 ed.prev.length, x21 := msgPtr,
      x22 := BitVec.ofNat 64 ed.next.length, x23 := ed.ctr.zeroExtend 64, sp := rb.sp - 64#64 } := by
    cases rCur; dsimp at hx0 hx19 hx20 hx21 hx22 hx23 hsp_cur
    subst hx0 hx19 hx20 hx21 hx22 hx23 hsp_cur; rfl
  (conv => arg 3; arg 2; arg 1; rw [hrcur]); dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, MsgPost112]
  sym_steps
  sym_call (prost_encode_varint_cap_atom_ok
    (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length) vecPtr bufPtr cap bs1 hvarint)
  have hs0 : SavedRegs64 rb { rCur with sp := rb.sp - 64#64, simd := rb_ret.simd } := savedRegs64_norm hs hcs
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)
  have hbs2_len : bs2.length =
      bs1.length + (encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)).length := List.length_append
  have hraw_def : EpochDirectionPB.encodeRaw ed =
      encodeUint32Field 1#32 ed.ctr ++ encodeBytesField 2#32 ed.next ++
        encodeBytesField 3#32 ed.prev := rfl
  sym_branch hbr_c
  · have hc0 : ed.ctr = 0#32 := beq_iff_eq.mp (by simpa using hbr_c)
    have hraw_c0 : EpochDirectionPB.encodeRaw ed =
        encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev := by
      rw [hraw_def, hc0, encodeUint32Field_zero, List.nil_append]
    have hraw_c0_len : (EpochDirectionPB.encodeRaw ed).length =
        (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length := by
      rw [hraw_c0, List.length_append]
    refine reaches_perm_from_2nd (dir_at_e0 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
      hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs2 (by omega)
      (by dsimp only [bs2]; rw [List.append_assoc, ← hraw_c0, List.append_assoc]; exact hout)
      (savedRegs64_step hs0) rfl rfl rfl rfl) ?_
    dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody, bs2]; sep_perm
  · have hc_ne : ed.ctr ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hbr_c)
    have henc_c : encodeUint32Field 1#32 ed.ctr =
        [0x08#8] ++ encodeVarint (ed.ctr.zeroExtend 64) := by
      rw [encodeUint32Field_ne_zero 1#32 ed.ctr hc_ne, encodeKey_1_varint]
    have _ := encodeVarint_len_pos (ed.ctr.zeroExtend 64)
    have hraw_c_len : (EpochDirectionPB.encodeRaw ed).length =
        1 + (encodeVarint (ed.ctr.zeroExtend 64)).length +
          (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length := by
      rw [hraw_def, henc_c]; simp only [List.length_append, List.length_singleton]
    have hfit_split : bs2.length + 1 + (encodeVarint (ed.ctr.zeroExtend 64)).length +
        (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length ≤ cap := by omega
    sep_rw [spqrByteVecCapOwn_drop_pure cap bs2 (by omega)]
    sym_steps; sym_branch hcap_eq
    · exfalso; exact bv64_cap_ne_len (by omega) hc63 hcap_eq
    · rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hbbd]; sym_steps
      sep_rw [spqrByteVecCapOwn_close_byte bs2 0x08#8 hvf (by omega)]
      sym_call (prost_encode_varint_cap_atom_ok (ed.ctr.zeroExtend 64)
        vecPtr bufPtr cap (bs2 ++ [0x08#8]) hvarint)
      let bsAfterC := (bs2 ++ [0x08#8]) ++ encodeVarint (ed.ctr.zeroExtend 64)
      have hout_after : bsAfterC ++ encodeBytesField 2#32 ed.next ++
          encodeBytesField 3#32 ed.prev = outFull := by
        dsimp only [bsAfterC, bs2]
        rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
            ← List.append_assoc [0x08#8], ← henc_c,
            ← List.append_assoc (encodeUint32Field 1#32 ed.ctr), ← hraw_def, ← dirPre, hout]
      refine reaches_perm_from_2nd (dir_at_e0 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
        hp1 hp2 hpl hsym_memcpy hctx hmemcpy bsAfterC
        (by dsimp only [bsAfterC]; simp only [List.length_append, List.length_singleton]; omega)
        hout_after (savedRegs64_norm hs0 hcs) rfl rfl rfl rfl) ?_
      dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody, bsAfterC, bs2]; sep_perm

private theorem dir_at_80 (bs1 : List (BitVec 8)) {rCur : MachineRegs}
    (hp_ne : ed.prev ≠ []) (hraw_lt64 : epochDirectionPBEncodedLen ed < 2 ^ 64)
    (hfit_rem : bs1.length + (dirPre ed).length ≤ cap) (hout : bs1 ++ dirPre ed = outFull)
    (hs : SavedRegs64 rb rCur)
    (hx8 : rCur.x8 = BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next))
    (hx19 : rCur.x19 = vecPtr) (hx20 : rCur.x20 = BitVec.ofNat 64 ed.prev.length)
    (hx21 : rCur.x21 = msgPtr) (hx22 : rCur.x22 = BitVec.ofNat 64 ed.next.length)
    (hx23 : rCur.x23 = ed.ctr.zeroExtend 64) :
    Reaches onExit (pl.atomAddr msgEncEpochDirectionAtom.id + 0x80#64)
      (ctx ∗ regsOwn rCur ∗
        ((StackFrame64 rb ∗ DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad) ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap bs1))
      (MsgPost112 (EpochDirectionPBOwn block msgPtr dq ed) vecPtr bufPtr cap outFull rb) := by
  have hcode := ctx_msg_enc_dir hctx; have hsp_cur := hs.1
  rcases id hp2 with ⟨_, hp_le, hp_63, _, _⟩; have hp_lt63 : ed.prev.length < 2 ^ 63 := by omega
  have hraw_eq : (EpochDirectionPB.encodeRaw ed).length = epochDirectionPBEncodedLen ed :=
    epochDirectionPBEncodedLen_eq_proto ed
  have hrcur : rCur = { rCur with
      x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next),
      x19 := vecPtr, x20 := BitVec.ofNat 64 ed.prev.length, x21 := msgPtr,
      x22 := BitVec.ofNat 64 ed.next.length, x23 := ed.ctr.zeroExtend 64, sp := rb.sp - 64#64 } := by
    cases rCur; dsimp at hx8 hx19 hx20 hx21 hx22 hx23 hsp_cur
    subst hx8 hx19 hx20 hx21 hx22 hx23 hsp_cur; rfl
  conv => arg 3; arg 2; arg 1; rw [hrcur]
  sym_steps to 0x9c
  conv => arg 3; arg 2; arg 1; simp only [countLeadingZeros64_bitvec_eq_clz, ubfm_eq_true,
    ↓reduceIte, hw_bytes_field_len hp_ne hp_lt63]
  sym_steps; sym_branch hhs
  · exfalso; exact adds_hs_false (a := bytesFieldEncodedLen ed.prev)
      (b := u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next)
      (by unfold epochDirectionPBEncodedLen at hraw_lt64; omega) (by simpa using hhs)
  · refine reaches_perm_from_2nd (dir_at_a4 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
      hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hfit_rem hout (savedRegs64_step hs)
      (by rw [bv64_ofNat_add (by unfold epochDirectionPBEncodedLen at hraw_lt64; omega), hraw_eq]
          unfold epochDirectionPBEncodedLen; rw [Nat.add_comm])
      rfl rfl rfl rfl rfl) ?_
    dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody]; sep_perm

private theorem dir_at_58 (bs1 : List (BitVec 8)) {rCur : MachineRegs}
    (hn_ne : ed.next ≠ []) (hraw_lt64 : epochDirectionPBEncodedLen ed < 2 ^ 64)
    (hfit_rem : bs1.length + (dirPre ed).length ≤ cap) (hout : bs1 ++ dirPre ed = outFull)
    (hs : SavedRegs64 rb rCur) (hx8 : rCur.x8 = BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr))
    (hx19 : rCur.x19 = vecPtr) (hx21 : rCur.x21 = msgPtr)
    (hx22 : rCur.x22 = BitVec.ofNat 64 ed.next.length) (hx23 : rCur.x23 = ed.ctr.zeroExtend 64) :
    Reaches onExit (pl.atomAddr msgEncEpochDirectionAtom.id + 0x58#64)
      (ctx ∗ regsOwn rCur ∗
        ((StackFrame64 rb ∗ DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad) ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap bs1))
      (MsgPost112 (EpochDirectionPBOwn block msgPtr dq ed) vecPtr bufPtr cap outFull rb) := by
  have hcode := ctx_msg_enc_dir hctx; have hsp_cur := hs.1; have hpad48 := hpad.1
  rcases id hp1 with ⟨_, hn_le, hn_63, _, _⟩; rcases id hp2 with ⟨_, hp_le, hp_63, _, _⟩
  have hn_lt63 : ed.next.length < 2 ^ 63 := by omega
  have hp_lt63 : ed.prev.length < 2 ^ 63 := by omega
  have hraw_eq : (EpochDirectionPB.encodeRaw ed).length = epochDirectionPBEncodedLen ed :=
    epochDirectionPBEncodedLen_eq_proto ed
  have hrcur : rCur = { rCur with
      x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr), x19 := vecPtr, x21 := msgPtr,
      x22 := BitVec.ofNat 64 ed.next.length, x23 := ed.ctr.zeroExtend 64, sp := rb.sp - 64#64 } := by
    cases rCur; dsimp at hx8 hx19 hx21 hx22 hx23 hsp_cur; subst hx8 hx19 hx21 hx22 hx23 hsp_cur; rfl
  conv => arg 3; arg 2; arg 1; rw [hrcur]
  dsimp only [DirMsgFrame, TwoVecFrame]; sym_steps to 0x74
  conv => arg 3; arg 2; arg 1; simp only [countLeadingZeros64_bitvec_eq_clz, ubfm_eq_true,
    ↓reduceIte, hw_bytes_field_len hn_ne hn_lt63]
  sym_steps
  have hx8_sum : BitVec.ofNat 64 (bytesFieldEncodedLen ed.next) +
      BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr) =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next) := by
    rw [bv64_ofNat_add (by unfold epochDirectionPBEncodedLen at hraw_lt64; omega), Nat.add_comm]
  sym_branch hbr_p
  · have hp0 : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_p)
    conv => arg 3; arg 2; arg 1; simp only [hx8_sum]
    sym_steps; sym_branch hlo
    · refine reaches_perm_from_2nd (dir_at_a4 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
        hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hfit_rem hout (savedRegs64_step hs)
        (by simp [hraw_eq, epochDirectionPBEncodedLen, hp0, bytesFieldEncodedLen])
        rfl rfl rfl rfl rfl) ?_
      dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody]; sep_perm
    · exfalso; exact adds_lo_false (b := u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next)
        (by unfold epochDirectionPBEncodedLen at hraw_lt64; omega) (by simpa using hlo)
  · have hp_ne : ed.prev ≠ [] := by intro h; simp [h] at hbr_p
    refine reaches_perm_from_2nd (dir_at_80 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
      hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hp_ne hraw_lt64 hfit_rem hout
      (savedRegs64_step hs) hx8_sum rfl rfl rfl rfl rfl) ?_
    dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody]; sep_perm

private theorem dir_at_1d0 (bs1 : List (BitVec 8)) {rCur : MachineRegs}
    (hn0 : ed.next = []) (hraw_lt64 : epochDirectionPBEncodedLen ed < 2 ^ 64)
    (hfit_rem : bs1.length + (dirPre ed).length ≤ cap) (hout : bs1 ++ dirPre ed = outFull)
    (hs : SavedRegs64 rb rCur) (hx8 : rCur.x8 = BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr))
    (hx19 : rCur.x19 = vecPtr) (hx21 : rCur.x21 = msgPtr)
    (hx22 : rCur.x22 = BitVec.ofNat 64 ed.next.length) (hx23 : rCur.x23 = ed.ctr.zeroExtend 64) :
    Reaches onExit (pl.atomAddr msgEncEpochDirectionAtom.id + 0x1d0#64)
      (ctx ∗ regsOwn rCur ∗
        ((StackFrame64 rb ∗ DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad) ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap bs1))
      (MsgPost112 (EpochDirectionPBOwn block msgPtr dq ed) vecPtr bufPtr cap outFull rb) := by
  have hcode := ctx_msg_enc_dir hctx; have hsp_cur := hs.1; have hpad48 := hpad.1
  rcases id hp2 with ⟨_, hp_le, hp_63, _, _⟩; have hp_lt63 : ed.prev.length < 2 ^ 63 := by omega
  have hraw_eq : (EpochDirectionPB.encodeRaw ed).length = epochDirectionPBEncodedLen ed :=
    epochDirectionPBEncodedLen_eq_proto ed
  have hrcur : rCur = { rCur with
      x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr), x19 := vecPtr, x21 := msgPtr,
      x22 := BitVec.ofNat 64 ed.next.length, x23 := ed.ctr.zeroExtend 64, sp := rb.sp - 64#64 } := by
    cases rCur; dsimp at hx8 hx19 hx21 hx22 hx23 hsp_cur; subst hx8 hx19 hx21 hx22 hx23 hsp_cur; rfl
  conv => arg 3; arg 2; arg 1; rw [hrcur]
  dsimp only [DirMsgFrame, TwoVecFrame]; sym_steps
  have hx8_sum : BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr) =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next) := by
    simp [hn0, bytesFieldEncodedLen]
  sym_branch hbr_p
  · have hp_ne : ed.prev ≠ [] := by intro h; simp [h] at hbr_p
    refine reaches_perm_from_2nd (dir_at_80 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
      hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hp_ne hraw_lt64 hfit_rem hout
      (savedRegs64_step hs) hx8_sum rfl rfl rfl rfl rfl) ?_
    dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody]; sep_perm
  · have hp0 : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_p)
    sym_steps; sym_branch hlo
    · refine reaches_perm_from_2nd (dir_at_a4 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
        hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hfit_rem hout (savedRegs64_step hs)
        (by simp [hraw_eq, epochDirectionPBEncodedLen, hn0, hp0, bytesFieldEncodedLen])
        rfl rfl rfl rfl rfl) ?_
      dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody]; sep_perm
    · exfalso; exact adds_lo_false (b := u32VarintFieldEncodedLen ed.ctr)
        (by unfold epochDirectionPBEncodedLen at hraw_lt64; omega) (by simpa using hlo)
end DirStages

/-! ## 3. Public Pre-Reserved `AbiCallOk` Contracts -/

public section

/-- Pre-reserved `prost::encoding::message::encode<ChainParams, Vec<u8>>`. -/
theorem prost_msg_encode_chain_params_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tag : BitVec 32) (p : ChainParamsPB) (vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr msgEncChainParamsAtom.id) ctx
      (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs) :=
  ProtoEncodeMsgABase.prost_msg_encode_chain_params_cap_atom_ok tag p vecPtr bufPtr cap bs hpl hctx

/-- Pre-reserved `prost::encoding::message::encode<Authenticator, Vec<u8>>` (hardcoded tag `2`). -/
theorem prost_msg_encode_authenticator_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (a : AuthenticatorPB) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (ProtoAuthenticatorOwn block msgPtr dq a)
        (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap bs 112) := by
  have hcode := ctx_msg_enc_auth hctx
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostMsgEncodeFixedTagCapSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hfit⟩ => ?_
  have hmsg_eq : encodeMessage ProtoAuthenticator.encodeRaw 2#32 a = [0x12#8] ++ authPre a := by
    unfold encodeMessage authPre; rw [encodeKey_2_lenDelim, List.append_assoc]
  have _ : 0 < (authPre a).length := by
    have := encodeVarint_len_pos (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)
    simp only [authPre, List.length_append]; omega
  have hmsg_len : (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length = 1 + (authPre a).length := by
    rw [hmsg_eq, List.length_append, List.length_singleton]
  have hraw_len_eq : (ProtoAuthenticator.encodeRaw a).length = authenticatorPBEncodedLen a :=
    authenticatorPBEncodedLen_eq_proto a
  (conv => arg 3; unfold ProtoAuthenticatorOwn)
  refine reaches_pull_pure_4_left fun hmsg48 => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ctx ∗ regsOwn rb ∗ StackBelow rb.sp 112 ∗ (SpqrByteVecOwn block msgPtr dq a.rootKey ∗
      SpqrByteVecOwn block (msgPtr + 24#64) dq a.macKey ∗ emp ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs)) ?_
  refine reaches_unpack_twoVec fun cap1 bufPtr1 cap2 bufPtr2 hp1 hp2 => ?_
  refine reaches_extract_vecCapFacts fun ⟨hv24, hc63, hbne, hbbd⟩ => ?_
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  rcases id hp1 with ⟨_, hr_le, hr_63, _, _⟩; rcases id hp2 with ⟨_, hm_le, hm_63, _, _⟩
  have hr_lt63 : a.rootKey.length < 2 ^ 63 := by omega
  have hm_lt63 : a.macKey.length < 2 ^ 63 := by omega
  have hrb : rb = { rb with x0 := msgPtr, x1 := vecPtr } := by
    cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl
  dsimp only [TwoVecFrame]; (conv => arg 3; arg 2; arg 1; rw [hrb])
  sep_rw [spqrByteVecCapOwn_drop_pure cap bs (by omega)]
  sym_stack_alloc 64; sym_steps; sym_branch hcap_eq
  · exfalso; exact bv64_cap_ne_len (by omega) hc63 hcap_eq
  · rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbbd]; sym_steps
    sep_rw [spqrByteVecCapOwn_close_byte bs 0x12#8 hvf (by omega)]
    let bs1 := bs ++ [0x12#8]; let outFull := bs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a
    have hout1 : bs1 ++ authPre a = outFull := by dsimp only [bs1, outFull]; rw [hmsg_eq, List.append_assoc]
    have hfit_rem : bs1.length + (authPre a).length ≤ cap := by
      dsimp only [bs1]; rw [List.length_append, List.length_singleton]; rw [hmsg_len] at hfit; omega
    have hraw_lt64 : bytesFieldEncodedLen a.rootKey + bytesFieldEncodedLen a.macKey < 2 ^ 64 := by
      have : (ProtoAuthenticator.encodeRaw a).length < 2 ^ 63 := by simp only [authPre, List.length_append] at hfit_rem; omega
      rw [hraw_len_eq] at this; unfold authenticatorPBEncodedLen at this; omega
    sym_branch hbr_r
    · have hr0 : a.rootKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_r)
      sym_steps; sym_branch hbr_m
      · have hm_ne : a.macKey ≠ [] := by intro h; simp [h] at hbr_m
        sym_steps to 0x88; (conv => arg 3; arg 2; arg 1; simp only [countLeadingZeros64_bitvec_eq_clz,
          ubfm_eq_true, ↓reduceIte, hw_bytes_field_len hm_ne hm_lt63]); sym_steps; sym_branch hhs
        · exfalso; exact adds_hs_false (a := bytesFieldEncodedLen a.macKey) (b := 0) (by omega) (by simpa using hhs)
        · refine reaches_perm_from_2nd (auth_at_90 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf
            hmsg48 hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hfit_rem hout1 ⟨rfl, {}⟩
            (by simp [hraw_len_eq, authenticatorPBEncodedLen, hr0, bytesFieldEncodedLen]) rfl rfl rfl rfl) ?_
          dsimp only [StackFrame64, TwoVecFrame, VecBody, bs1]; sep_perm
      · have hm0 : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_m)
        sym_steps to 0x90
        refine reaches_perm_from_2nd (auth_at_90 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf
          hmsg48 hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hfit_rem hout1 ⟨rfl, {}⟩
          (by simp [hraw_len_eq, authenticatorPBEncodedLen, hr0, hm0, bytesFieldEncodedLen]) rfl rfl rfl rfl) ?_
        dsimp only [StackFrame64, TwoVecFrame, VecBody, bs1]; sep_perm
    · have hr_ne : a.rootKey ≠ [] := by intro h; simp [h] at hbr_r
      sym_steps; (conv => arg 3; arg 2; arg 1; simp only [countLeadingZeros64_bitvec_eq_clz,
        ubfm_eq_true, ↓reduceIte, hw_bytes_field_len hr_ne hr_lt63]); sym_branch hbr_m
      · have hm0 : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_m)
        sym_steps; sym_branch hlo
        · refine reaches_perm_from_2nd (auth_at_90 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf
            hmsg48 hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hfit_rem hout1 ⟨rfl, {}⟩
            (by simp [hraw_len_eq, authenticatorPBEncodedLen, hm0, bytesFieldEncodedLen])
            rfl rfl rfl rfl) ?_
          dsimp only [StackFrame64, TwoVecFrame, VecBody, bs1]; sep_perm
        · exfalso; exact adds_lo_false (b := bytesFieldEncodedLen a.rootKey) (by omega) (by simpa using hlo)
      · have hm_ne : a.macKey ≠ [] := by intro h; simp [h] at hbr_m
        sym_steps to 0x88
        conv => arg 3; arg 2; arg 1; simp only [countLeadingZeros64_bitvec_eq_clz, ubfm_eq_true,
          ↓reduceIte, hw_bytes_field_len hm_ne hm_lt63]
        sym_steps; sym_branch hhs
        · exfalso; exact adds_hs_false (a := bytesFieldEncodedLen a.macKey)
            (b := bytesFieldEncodedLen a.rootKey) (by omega) (by simpa using hhs)
        · refine reaches_perm_from_2nd (auth_at_90 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf
            hmsg48 hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hfit_rem hout1 ⟨rfl, {}⟩
            (by rw [bv64_ofNat_add (by omega), hraw_len_eq]; unfold authenticatorPBEncodedLen; rw [Nat.add_comm])
            rfl rfl rfl rfl) ?_
          dsimp only [StackFrame64, TwoVecFrame, VecBody, bs1]; sep_perm

/-- Pre-reserved `prost::encoding::message::encode<EpochDirection, Vec<u8>>` (dynamic tag). -/
theorem prost_msg_encode_epoch_direction_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (ed : EpochDirectionPB) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncEpochDirectionAtom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (EpochDirectionPBOwn block msgPtr dq ed)
        (encodeMessage EpochDirectionPB.encodeRaw tag ed) cap bs 112) := by
  have hcode := ctx_msg_enc_dir hctx; have hvarint := ctx_encode_varint hctx
  have hv28 := veneer_none_of_all hpl.ven_msg_enc_dir (off := 0x28)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostMsgEncodeDynTagCapSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, _, _, hfit⟩ => ?_
  have hmsg_eq : encodeMessage EpochDirectionPB.encodeRaw tag ed =
      encodeKey tag .lengthDelimited ++ dirPre ed := by unfold encodeMessage dirPre; rw [List.append_assoc]
  have hmsg_len : (encodeMessage EpochDirectionPB.encodeRaw tag ed).length =
      (encodeKey tag .lengthDelimited).length + (dirPre ed).length := by rw [hmsg_eq, List.length_append]
  have hraw_len_eq : (EpochDirectionPB.encodeRaw ed).length = epochDirectionPBEncodedLen ed :=
    epochDirectionPBEncodedLen_eq_proto ed
  (conv => arg 3; unfold EpochDirectionPBOwn)
  refine reaches_pull_exists_4 fun pad => reaches_pull_pure_4_left fun hpad => ?_
  have hpad56 := hpad.1
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ctx ∗ regsOwn rb ∗ StackBelow rb.sp 112 ∗ (SpqrByteVecOwn block msgPtr dq ed.next ∗
      SpqrByteVecOwn block (msgPtr + 24#64) dq ed.prev ∗
      (ptsToU32 (msgPtr + 48#64) dq ed.ctr ∗ ptsTo (msgPtr + 52#64) dq pad) ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs)) ?_
  refine reaches_unpack_twoVec fun cap1 bufPtr1 cap2 bufPtr2 hp1 hp2 => ?_
  refine reaches_extract_vecCapFacts fun ⟨hv24, hc63, hbne, hbbd⟩ => ?_
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  rcases id hp1 with ⟨_, hn_le, hn_63, _, _⟩; have hn_lt63 : ed.next.length < 2 ^ 63 := by omega
  dsimp only [TwoVecFrame]; sym_stack_alloc 64; sym_steps; rw [hx0, hx1, hx2]
  (conv => arg 3; arg 2; arg 1; simp only [orr_tag_w_eq])
  have _ : bs.length + (encodeKey tag .lengthDelimited).length ≤ cap := by rw [hmsg_len] at hfit; omega
  sym_call (prost_encode_varint_cap_atom_ok
    (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64) vecPtr bufPtr cap bs hvarint)
  have hs1 : SavedRegs64 rb { rb with sp := rb.sp - 64#64, simd := rb_ret.simd } :=
    savedRegs64_norm (rPrev := { rb with sp := rb.sp - 64#64 }) ⟨rfl, {}⟩ hcs
  let bs1 := bs ++ encodeKey tag .lengthDelimited; let outFull := bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed
  have hout1 : bs1 ++ dirPre ed = outFull := by dsimp only [bs1, outFull]; rw [hmsg_eq, List.append_assoc]
  have hfit_rem : bs1.length + (dirPre ed).length ≤ cap := by
    dsimp only [bs1]; rw [List.length_append]; rw [hmsg_len] at hfit; omega
  have hraw_lt64 : epochDirectionPBEncodedLen ed < 2 ^ 64 := by
    have : (EpochDirectionPB.encodeRaw ed).length < 2 ^ 63 := by simp only [dirPre, List.length_append] at hfit_rem; omega
    rw [hraw_len_eq] at this; omega
  sym_steps; sym_branch hbr_c
  · have hc0 : ed.ctr = 0#32 := beq_iff_eq.mp (by simpa using hbr_c)
    have hx8_c0 : (0#64 : BitVec 64) = BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr) := by
      simp [hc0, u32VarintFieldEncodedLen]
    sym_steps; sym_branch hbr_n
    · have hn_ne : ed.next ≠ [] := by intro h; simp [h] at hbr_n
      refine reaches_perm_from_2nd (dir_at_58 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
        hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hn_ne hraw_lt64 hfit_rem hout1
        (savedRegs64_step hs1) hx8_c0 rfl rfl rfl rfl) ?_
      dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody, bs1]; sep_perm
    · have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_n)
      refine reaches_perm_from_2nd (dir_at_1d0 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
        hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hn0 hraw_lt64 hfit_rem hout1
        (savedRegs64_step hs1) hx8_c0 rfl rfl rfl rfl) ?_
      dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody, bs1]; sep_perm
  · have hc_ne : ed.ctr ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hbr_c)
    sym_steps; (conv => arg 3; arg 2; arg 1; simp only [countLeadingZeros64_bitvec_eq_clz,
      ubfm_eq_true, ↓reduceIte, hw_u32_field_len_64 hc_ne]); sym_branch hbr_n
    · have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_n)
      refine reaches_perm_from_2nd (dir_at_1d0 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
        hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hn0 hraw_lt64 hfit_rem hout1
        (savedRegs64_step hs1) rfl rfl rfl rfl rfl) ?_
      dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody, bs1]; sep_perm
    · have hn_ne : ed.next ≠ [] := by intro h; simp [h] at hbr_n
      refine reaches_perm_from_2nd (dir_at_58 bufPtr1 bufPtr2 cap1 cap2 hsp hsp_bound hvf hpad
        hp1 hp2 hpl hsym_memcpy hctx hmemcpy bs1 hn_ne hraw_lt64 hfit_rem hout1
        (savedRegs64_step hs1) rfl rfl rfl rfl rfl) ?_
      dsimp only [StackFrame64, DirMsgFrame, TwoVecFrame, VecBody, bs1]; sep_perm

end
end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA
