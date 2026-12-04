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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytes
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase

/-!
# SPQR v1.6.0 `unchunked::EkSentCt1Received::encode` (`ProtoEncodeMsgCBase`)

Shared 64-byte stack-frame, `u64` / `Option<Authenticator>` / `bytes` field helpers, and the
pre-reserved `AbiCallOk` contract for `prost::encoding::message::encode` on
`pqrpb::v1_state::unchunked::EkSentCt1Received` (`msgEncUcEkSentCt1RecvAtom`, hardcoded tag
`1#32`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeKey encodeUint64Field encodeBytesUncond encodeBytesField
  encodeMessage encodeOptMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedEkSentCt1ReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encLenUcEkSentCt1RecvAtom msgEncAuthenticatorAtom
  msgEncUcEkSentCt1RecvAtom msgEncUcCt1SentAtom
  ProtoEncodePlacement ProtoEncodeCodeCtx
  veneer_none_of_all SpqrByteVecCapOwn uninit_split_at ptsTo_append_at
  prostMsgEncodeFixedTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  bv64_ofNat_add_one encodeVarint_len_pos reaches_perm_from_2nd
  prost_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytes (
  bv64_ofNat_eq_zero_iff bv64_ofNat_ne_zero_iff bv64_sub_lt_iff bv64_add_ofNat
  reaches_perm_after_2
  VecElemTail unpack_vec_elem vecElemTail_pos pack_vec_elem pack_byteVecCapOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (
  ctx_code_encode_varint bv64_cap_ne_len encodeKey_pos encodeMessage_len_eq
  reaches_cap_bounds store_byte_cap_close
)

/-! ## 1. 64-Byte Stack Frame, Callee-Saved Helpers, & Pure Field Lemmas -/

theorem ctx_code_msg_uc_ek_ct1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded msgEncUcEkSentCt1RecvAtom pl :=
  Entails.trans hctx (by unfold ProtoEncodeCodeCtx; sep_cancel)

theorem ctx_code_msg_uc_ct1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded msgEncUcCt1SentAtom pl :=
  Entails.trans hctx (by unfold ProtoEncodeCodeCtx; sep_cancel)

theorem encodeUint64Field_zero (tag : BitVec 32) :
    encodeUint64Field tag 0#64 = [] := by
  simp [encodeUint64Field]

theorem encodeUint64Field_nonzero {tag : BitVec 32} {v : BitVec 64} (hv : v ≠ 0#64) :
    encodeUint64Field tag v = encodeKey tag .varint ++ encodeVarint v := by
  simp [encodeUint64Field, hv]

theorem encodeBytesField_nil (tag : BitVec 32) :
    encodeBytesField tag [] = [] := rfl

theorem encodeBytesField_pos {tag : BitVec 32} {v : List (BitVec 8)} (hpos : 1 ≤ v.length) :
    encodeBytesField tag v =
      encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 v.length) ++ v := by
  cases v with
  | nil => simp at hpos
  | cons _ _ => rfl

theorem cmn_one_ofNat_eq_zero_false {cap : Nat} (h63 : cap < 2 ^ 63) :
    ((BitVec.ofNat 64 cap + 1#64) == 0#64) = false := by
  apply beq_false_of_ne
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at h
  change (cap + 1) % 2 ^ 64 = 0 at h
  rw [Nat.mod_eq_of_lt (by omega : cap + 1 < 2 ^ 64)] at h
  omega

theorem reaches_perm_after_1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post)
    (hperm : A ∗ rest ⊢ Q_rest) :
    Reaches onExit pc (A ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre
    (by sep_perm : A ∗ ctx ∗ regsOwn r ∗ rest ⊢ ctx ∗ regsOwn r ∗ (A ∗ rest))
    (reaches_perm_from_2nd h hperm)

@[expose] def MsgCSavedRegs (rb rCur : MachineRegs) : Prop :=
  rCur.sp = rb.sp - 64#64 ∧
  CalleeSavedPreserved { rb with
    sp := rb.sp - 64#64,
    x19 := rCur.x19, x20 := rCur.x20, x21 := rCur.x21,
    x22 := rCur.x22, x23 := rCur.x23, x29 := rCur.x29 } rCur

theorem msgCSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : MsgCSavedRegs rb rCur)
    (hsp : rNext.sp = rb.sp - 64#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { rCur with x19 := rNext.x19, x20 := rNext.x20, x21 := rNext.x21,
                  x22 := rNext.x22, x23 := rNext.x23, x29 := rNext.x29,
                  sp := rNext.sp } rNext := by exact {}) :
    MsgCSavedRegs rb rNext := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
    x24_eq := hnext.x24_eq.trans hcs.x24_eq, x25_eq := hnext.x25_eq.trans hcs.x25_eq,
    x26_eq := hnext.x26_eq.trans hcs.x26_eq, x27_eq := hnext.x27_eq.trans hcs.x27_eq,
    x28_eq := hnext.x28_eq.trans hcs.x28_eq, x29_eq := rfl, sp_eq := hsp,
    d8_eq := hnext.d8_eq.trans hcs.d8_eq, d9_eq := hnext.d9_eq.trans hcs.d9_eq,
    d10_eq := hnext.d10_eq.trans hcs.d10_eq, d11_eq := hnext.d11_eq.trans hcs.d11_eq,
    d12_eq := hnext.d12_eq.trans hcs.d12_eq, d13_eq := hnext.d13_eq.trans hcs.d13_eq,
    d14_eq := hnext.d14_eq.trans hcs.d14_eq, d15_eq := hnext.d15_eq.trans hcs.d15_eq }⟩

theorem msgCSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : MsgCSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 64#64 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21,
                  x22 := rMid.x22, x23 := rMid.x23, x29 := rMid.x29,
                  sp := rMid.sp } rMid := by exact {}) :
    MsgCSavedRegs rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
        x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
    x24_eq := hmid.x24_eq.trans hcs.x24_eq, x25_eq := hmid.x25_eq.trans hcs.x25_eq,
    x26_eq := hmid.x26_eq.trans hcs.x26_eq, x27_eq := hmid.x27_eq.trans hcs.x27_eq,
    x28_eq := hmid.x28_eq.trans hcs.x28_eq, x29_eq := rfl, sp_eq := hsp,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq),
    d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq),
    d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq),
    d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq),
    d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq) }⟩

theorem msgCSavedRegs_epilogue {rb rCur rRet : MachineRegs}
    (hs : MsgCSavedRegs rb rCur)
    (hx19 : rRet.x19 = rb.x19 := by rfl) (hx20 : rRet.x20 = rb.x20 := by rfl)
    (hx21 : rRet.x21 = rb.x21 := by rfl) (hx22 : rRet.x22 = rb.x22 := by rfl)
    (hx23 : rRet.x23 = rb.x23 := by rfl) (hx29 : rRet.x29 = rb.x29 := by rfl)
    (hsp : rRet.sp = rb.sp := by rfl)
    (hrest : CalleeSavedPreserved
      { rCur with x19 := rRet.x19, x20 := rRet.x20, x21 := rRet.x21,
                  x22 := rRet.x22, x23 := rRet.x23, x29 := rRet.x29,
                  sp := rRet.sp } rRet := by exact {}) :
    CalleeSavedPreserved rb rRet := by
  rcases hs with ⟨_, hcs⟩
  exact {
    x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22, x23_eq := hx23,
    x24_eq := hrest.x24_eq.trans hcs.x24_eq, x25_eq := hrest.x25_eq.trans hcs.x25_eq,
    x26_eq := hrest.x26_eq.trans hcs.x26_eq, x27_eq := hrest.x27_eq.trans hcs.x27_eq,
    x28_eq := hrest.x28_eq.trans hcs.x28_eq, x29_eq := hx29, sp_eq := hsp,
    d8_eq := hrest.d8_eq.trans hcs.d8_eq, d9_eq := hrest.d9_eq.trans hcs.d9_eq,
    d10_eq := hrest.d10_eq.trans hcs.d10_eq, d11_eq := hrest.d11_eq.trans hcs.d11_eq,
    d12_eq := hrest.d12_eq.trans hcs.d12_eq, d13_eq := hrest.d13_eq.trans hcs.d13_eq,
    d14_eq := hrest.d14_eq.trans hcs.d14_eq, d15_eq := hrest.d15_eq.trans hcs.d15_eq }

@[expose] def MsgCStackFrame (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 64#64) subStack ∗
  ptsTo (rb.sp - 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 (rb.sp - 64#64 + 16#64) .full rb.x23 ∗
  ptsToUninit (rb.sp - 64#64 + 24#64) 8 ∗
  ptsTo (rb.sp - 64#64 + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 64#64 + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

/-! ## 2. `unchunked::EkSentCt1Received::encode` (`prost_msg_encode_uc_ek_sent_ct1_recv_cap_with_deps_ok`) -/

set_option maxHeartbeats 400000 in
theorem prost_msg_encode_uc_ek_sent_ct1_recv_cap_with_deps_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcEkSentCt1RecvAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (V1State.Unchunked.EkSentCt1Received.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x30#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr msgEncUcEkSentCt1RecvAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) cap bs 176) := by
  have hcode := ctx_code_msg_uc_ek_ct1 hctx
  have hvarint := ctx_code_encode_varint hctx
  have hv44 := veneer_none_of_all hpl.ven_msg_enc_uc_ekct1 (off := 0x44)
  have hv4c := veneer_none_of_all hpl.ven_msg_enc_uc_ekct1 (off := 0x4c)
  have hv80 := veneer_none_of_all hpl.ven_msg_enc_uc_ekct1 (off := 0x80)
  have hv98 := veneer_none_of_all hpl.ven_msg_enc_uc_ekct1 (off := 0x98)
  have hvd4 := veneer_none_of_all hpl.ven_msg_enc_uc_ekct1 (off := 0xd4)
  have hvfc := veneer_none_of_all hpl.ven_msg_enc_uc_ekct1 (off := 0xfc)
  have hv140 := veneer_none_of_all hpl.ven_msg_enc_uc_ekct1 (off := 0x140)
  have hv168 := veneer_none_of_all hpl.ven_msg_enc_uc_ekct1 (off := 0x168)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [prostMsgEncodeFixedTagCapSpec]
  refine Reaches.mono_pre
    (show _ ⊢ ⌜rb.x0 = msgPtr ∧ rb.x1 = vecPtr ∧
        bs.length +
          (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u).length ≤ cap⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 176 ∗
        UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs) by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1, hfit⟩ => ?_)
  have hmsg_len := encodeMessage_len_eq V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u
  have hraw_len_eq :
      (V1State.Unchunked.EkSentCt1Received.encodeRaw u).length =
        V1State.Unchunked.EkSentCt1Received.encodedLen u := rfl
  rw [hraw_len_eq] at hmsg_len
  have hkey1 : encodeKey 1#32 .lengthDelimited = [10#8] := by decide
  have hpos_cap : 1 ≤ cap := by
    have := encodeKey_pos 1#32 .lengthDelimited; omega
  have hc0 : cap ≠ 0 := by omega
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with x0 := msgPtr, x1 := vecPtr } by
    cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl]
  refine reaches_cap_bounds hpos_cap (by sep_frame; exact Entails.rfl)
    fun hvec24 _ hcap63 hbufNe hbufBd => ?_
  sym_stack_alloc 64
  sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
  simp only [hc0, ↓reduceIte]
  sym_steps; sym_branch hbeq0
  · exfalso
    have hbs_lt : bs.length < cap := by
      have := encodeKey_pos 1#32 .lengthDelimited; omega
    exact bv64_cap_ne_len hbs_lt (by omega) (by simpa using hbeq0)
  · rw [uninit_split_at bufPtr bs.length 1 cap (by
      have := encodeKey_pos 1#32 .lengthDelimited; omega) hbufBd]
    sym_steps
    rw [bv64_ofNat_add_one (by
      have := encodeKey_pos 1#32 .lengthDelimited; omega : bs.length + 1 < 2 ^ 64)]
    sep_rw [store_byte_cap_close vecPtr bufPtr cap bs 10#8
      hvec24 (by have := encodeKey_pos 1#32 .lengthDelimited; omega) hcap63 hbufNe hbufBd]
    have hs0 : MsgCSavedRegs rb { rb with
        x0 := msgPtr, x1 := BitVec.ofNat 64 bs.length,
        x8 := bufPtr, x9 := BitVec.zeroExtend 64 (BitVec.truncate 32 10#64),
        x10 := BitVec.ofNat 64 (bs.length + 1),
        x19 := vecPtr, x20 := msgPtr,
        x29 := rb.sp - 64#64, sp := rb.sp - 64#64,
        pstate := Carbon.subPState (BitVec.ofNat 64 cap) (BitVec.ofNat 64 bs.length) } := ⟨rfl, {}⟩
    have hpure_len : msgPtr = msgPtr ∧
        V1State.Unchunked.EkSentCt1Received.encodedLen u < 2 ^ 63 := by
      refine ⟨rfl, ?_⟩
      have : V1State.Unchunked.EkSentCt1Received.encodedLen u =
        (V1State.Unchunked.EkSentCt1Received.encodeRaw u).length := rfl
      omega
    sym_call henc_len
    have hcs_len : CalleeSavedPreserved _ _ := ‹_›
    have hs_len := msgCSavedRegs_after_call hs0 hcs_len
    sym_open_inv as ⟨hx0_len⟩
    sym_steps
    have hcall_l := prost_encode_varint_cap_atom_ok (onExit := onExit)
      (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u))
      vecPtr bufPtr cap (bs ++ [10#8]) hvarint
    have hpure_l :
        _ ∧ vecPtr = vecPtr ∧
        bs.length + 1 +
          (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u))).length ≤ cap :=
      ⟨hx0_len, rfl, by rw [hkey1] at hmsg_len; simp at hmsg_len; omega⟩
    sym_call hcall_l
    have hcs_l : CalleeSavedPreserved _ _ := ‹_›
    have hs_l := msgCSavedRegs_after_call hs_len hcs_l
    generalize hbs0_def :
        (bs ++ [10#8]) ++
          encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)) = bs0
    let bs1 := bs0 ++ encodeUint64Field 1#32 u.epoch
    let bs2 := bs1 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth
    let bs3 := bs2 ++ encodeBytesField 3#32 u.dk
    let bs4 := bs3 ++ encodeBytesField 4#32 u.ct1
    have hraw_def : V1State.Unchunked.EkSentCt1Received.encodeRaw u =
        encodeUint64Field 1#32 u.epoch ++
          encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
          encodeBytesField 3#32 u.dk ++
          encodeBytesField 4#32 u.ct1 := rfl
    have hbs4_eq : bs4 =
        bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
      simp [bs4, bs3, bs2, bs1, ← hbs0_def, encodeMessage, hkey1, hraw_def,
        V1State.Unchunked.EkSentCt1Received.encodedLen, List.append_assoc]
    have hbs4_le : bs4.length ≤ cap := by rw [hbs4_eq, List.length_append]; exact hfit
    have hbs3_le : bs3.length + (encodeBytesField 4#32 u.ct1).length ≤ cap := by
      simpa [bs4, List.length_append] using hbs4_le
    have hbs2_le : bs2.length + (encodeBytesField 3#32 u.dk).length ≤ cap := by
      have : bs2.length + (encodeBytesField 3#32 u.dk).length ≤ bs3.length := by
        simp [bs3, List.length_append]
      omega
    have hbs1_le : bs1.length +
        (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap := by
      have : bs1.length +
          (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ bs2.length := by
        simp [bs2, List.length_append]
      omega
    have hbs0_le : bs0.length + (encodeUint64Field 1#32 u.epoch).length ≤ cap := by
      have : bs0.length + (encodeUint64Field 1#32 u.epoch).length ≤ bs1.length := by
        simp [bs1, List.length_append]
      omega
    sym_open_inv [UnchunkedEkSentCt1ReceivedPBOwn] as ⟨hmsg104⟩
    -- Join at +0x84 after field 1 (epoch : u64)
    suffices h_at_84 : ∀ {r1 : MachineRegs},
        MsgCSavedRegs rb r1 → r1.x19 = vecPtr → r1.x20 = msgPtr →
        Reaches onExit (pl.atomAddr msgEncUcEkSentCt1RecvAtom.id + 0x84#64)
          (ctx ∗ regsOwn r1 ∗ MsgCStackFrame rb 112 ∗
            SpqrByteVecOwn block msgPtr dq u.dk ∗
            SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap bs1)
          _ by
      sym_steps; sym_branch hcbz1
      · have hz : u.epoch = 0#64 := by simpa using hcbz1
        have he1 : bs0 = bs1 := by simp [bs1, hz, encodeUint64Field_zero]
        apply reaches_perm_from_2nd
        · exact h_at_84 (msgCSavedRegs_step hs_l) rfl rfl
        · rw [he1]; dsimp only [MsgCStackFrame]; sep_perm
      · have hnz : u.epoch ≠ 0#64 := by simpa using hcbz1
        have he1 : encodeUint64Field 1#32 u.epoch = [8#8] ++ encodeVarint u.epoch := by
          rw [encodeUint64Field_nonzero hnz]; rfl
        have hv_pos := encodeVarint_len_pos u.epoch
        have hbs0_lt : bs0.length < cap := by rw [he1] at hbs0_le; simp at hbs0_le; omega
        generalize hb0_gen : bs0 = b0Atom
        rw [hb0_gen] at hbs0_lt hbs0_le
        sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
        simp only [hc0, ↓reduceIte]
        sym_steps; sym_branch hbeq1
        · exfalso
          exact bv64_cap_ne_len hbs0_lt (by omega) (by simpa using hbeq1)
        · rw [uninit_split_at bufPtr b0Atom.length 1 cap (by omega) hbufBd]
          sym_steps
          rw [bv64_ofNat_add_one (by omega : b0Atom.length + 1 < 2 ^ 64)]
          sep_rw [store_byte_cap_close vecPtr bufPtr cap b0Atom 8#8
            hvec24 (by omega) hcap63 hbufNe hbufBd]
          have hcall_u1 := prost_encode_varint_cap_atom_ok (onExit := onExit)
            u.epoch vecPtr bufPtr cap (b0Atom ++ [8#8]) hvarint
          have hfit_u1 : b0Atom.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
            rw [he1] at hbs0_le; simp at hbs0_le; omega
          sym_call hcall_u1
          have hcs_u1 : CalleeSavedPreserved _ _ := ‹_›
          have hs_u1 := msgCSavedRegs_after_call hs_l hcs_u1
          have hbs1_eq : (b0Atom ++ [8#8]) ++ encodeVarint u.epoch = bs1 := by
            simp [bs1, ← hb0_gen, he1, List.append_assoc]
          apply reaches_perm_from_2nd
          · exact h_at_84 (msgCSavedRegs_step hs_u1) rfl rfl
          · rw [hbs1_eq]; dsimp only [MsgCStackFrame]; sep_perm
    intro r1 hs1 hx19_1 hx20_1
    -- Join at +0x9c after field 2 (auth : Option ProtoAuthenticator)
    suffices h_at_9c : ∀ {r2 : MachineRegs},
        MsgCSavedRegs rb r2 → r2.x19 = vecPtr → r2.x20 = msgPtr →
        Reaches onExit (pl.atomAddr msgEncUcEkSentCt1RecvAtom.id + 0x9c#64)
          (ctx ∗ regsOwn r2 ∗ MsgCStackFrame rb 112 ∗
            SpqrByteVecOwn block msgPtr dq u.dk ∗
            SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap bs2)
          _ by
      dsimp only [MsgCStackFrame]
      have hsp1 := hs1.1
      conv => arg 3; arg 2; arg 1; rw [show r1 = { r1 with
          x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
        cases r1; dsimp at hx19_1 hx20_1 hsp1; subst hx19_1 hx20_1 hsp1; rfl]
      cases hopt : u.auth with
      | none =>
        dsimp only [OptProtoAuthenticatorOwn]
        sym_open_inv as ⟨tail, ha48, htail40⟩
        sym_steps to 0x9c
        have hnone_close :
            (ptsToU64 (msgPtr + 0x30#64) dq vecNoneNicheWord ∗
              ptsTo ((msgPtr + 0x30#64) + 8#64) dq tail) ⊢
            OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq none := by
          dsimp only [OptProtoAuthenticatorOwn]
          refine Entails.trans ?_ (sepExists_intro _ tail)
          exact pure_sepConj_intro_left ⟨ha48, htail40⟩ (by sep_perm)
        have hoff38 : (msgPtr + 0x30#64) + 8#64 = msgPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
        rw [hoff38] at hnone_close
        sep_rw [hnone_close]
        have he2 : bs1 = bs2 := by simp [bs2, hopt, encodeOptMessage]
        apply reaches_perm_after_1
        · exact h_at_9c (msgCSavedRegs_step hs1) rfl rfl
        · simp only [hopt, he2, MsgCStackFrame]; sep_perm
      | some a =>
        dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
        sym_open_inv as ⟨ha48⟩
        rw [unpack_vec_elem block (msgPtr + 0x30#64) dq a.rootKey]
        sym_open_inv as ⟨rkCap, rkPtr, hrk24, hrk_le, hrk63, hrkNe, hrkBd⟩
        have hoff_rk8 : (msgPtr + 0x30#64) + 8#64 = msgPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
        have hoff_rk16 : (msgPtr + 0x30#64) + 16#64 = msgPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
        rw [hoff_rk8, hoff_rk16]
        sym_steps; sym_branch hcmn
        · exfalso
          have hfalse := cmn_one_ofNat_eq_zero_false hrk63
          simp_all
        · sym_steps
          rw [← hoff_rk8, ← hoff_rk16]
          have hrk_pack := pack_vec_elem block (msgPtr + 0x30#64) rkPtr dq rkCap a.rootKey
            hrk24 hrk_le hrk63 hrkNe hrkBd
          sep_rw [hrk_pack]
          have hauth_pack :
              (SpqrByteVecOwn block (msgPtr + 0x30#64) dq a.rootKey ∗
                SpqrByteVecOwn block ((msgPtr + 0x30#64) + 24#64) dq a.macKey) ⊢
              ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq a := by
            unfold ProtoAuthenticatorOwn
            exact pure_sepConj_intro_left ha48 (by sep_perm)
          sep_rw [hauth_pack]
          have hcall_a := hauth a bs1
          have hpure_a :
              msgPtr + 0x30#64 = msgPtr + 0x30#64 ∧ vecPtr = vecPtr ∧
              bs1.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length ≤ cap := by
            refine ⟨rfl, rfl, ?_⟩
            simpa [hopt, encodeOptMessage] using hbs1_le
          sym_call hcall_a
          have hcs_a : CalleeSavedPreserved _ _ := ‹_›
          have hs_a := msgCSavedRegs_after_call hs1 hcs_a
          have hbs2_eq : bs1 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a = bs2 := by
            simp [bs2, hopt, encodeOptMessage]
          apply reaches_perm_from_2nd
          · exact h_at_9c (msgCSavedRegs_step hs_a) rfl rfl
          · simp only [hopt, hbs2_eq, MsgCStackFrame, OptProtoAuthenticatorOwn]; sep_perm
    intro r2 hs2 hx19_2 hx20_2
    -- Join at +0x108 after field 3 (dk : Vec<u8> at +0x00, tag 3 = 0x1a)
    suffices h_at_108 : ∀ {r3 : MachineRegs},
        MsgCSavedRegs rb r3 → r3.x19 = vecPtr → r3.x20 = msgPtr →
        Reaches onExit (pl.atomAddr msgEncUcEkSentCt1RecvAtom.id + 0x108#64)
          (ctx ∗ regsOwn r3 ∗ MsgCStackFrame rb 112 ∗
            SpqrByteVecOwn block msgPtr dq u.dk ∗
            SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap bs3)
          _ by
      dsimp only [MsgCStackFrame]
      have hsp2 := hs2.1
      conv => arg 3; arg 2; arg 1; rw [show r2 = { r2 with
          x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
        cases r2; dsimp at hx19_2 hx20_2 hsp2; subst hx19_2 hx20_2 hsp2; rfl]
      rw [unpack_vec_elem block msgPtr dq u.dk]
      sym_open_inv as ⟨dkCap, dkPtr, hdk24, hdk_le, hdk63, hdkNe, hdkBd⟩
      sym_steps; sym_branch hcbz_dk
      · have hlen0 : u.dk.length = 0 :=
          (bv64_ofNat_eq_zero_iff (by omega : u.dk.length < 2 ^ 64)).mp (by simpa using hcbz_dk)
        have hdknil : u.dk = [] := List.eq_nil_of_length_eq_zero hlen0
        have he3 : bs2 = bs3 := by simp [bs3, hdknil, encodeBytesField_nil]
        have hdk_pack := pack_vec_elem block msgPtr dkPtr dq dkCap u.dk
          hdk24 hdk_le hdk63 hdkNe hdkBd
        sep_rw [hdk_pack]
        apply reaches_perm_after_1
        · exact h_at_108 (msgCSavedRegs_step hs2) rfl rfl
        · rw [he3]; dsimp only [MsgCStackFrame]; sep_perm
      · have hdk_pos : 1 ≤ u.dk.length :=
          (bv64_ofNat_ne_zero_iff (by omega : u.dk.length < 2 ^ 64)).mp (by simpa using hcbz_dk)
        have he3 : encodeBytesField 3#32 u.dk =
            [26#8] ++ encodeVarint (BitVec.ofNat 64 u.dk.length) ++ u.dk := by
          rw [encodeBytesField_pos hdk_pos]; rfl
        have hv_pos := encodeVarint_len_pos (BitVec.ofNat 64 u.dk.length)
        have hbs2_lt : bs2.length < cap := by
          rw [he3] at hbs2_le; simp [List.length_append] at hbs2_le; omega
        generalize hb2_gen : bs2 = b2Atom
        rw [hb2_gen] at hbs2_lt hbs2_le
        sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
        simp only [hc0, ↓reduceIte]
        sym_steps; sym_branch hbeq_dk
        · exfalso
          exact bv64_cap_ne_len hbs2_lt (by omega) (by simpa using hbeq_dk)
        · rw [uninit_split_at bufPtr b2Atom.length 1 cap (by omega) hbufBd]
          sym_steps
          rw [bv64_ofNat_add_one (by omega : b2Atom.length + 1 < 2 ^ 64)]
          sep_rw [store_byte_cap_close vecPtr bufPtr cap b2Atom 26#8
            hvec24 (by omega) hcap63 hbufNe hbufBd]
          have hcall_dk := prost_encode_varint_cap_atom_ok (onExit := onExit)
            (BitVec.ofNat 64 u.dk.length) vecPtr bufPtr cap (b2Atom ++ [26#8]) hvarint
          have hfit_dk :
              b2Atom.length + 1 + (encodeVarint (BitVec.ofNat 64 u.dk.length)).length ≤ cap := by
            rw [he3] at hbs2_le; simp at hbs2_le; omega
          sym_call hcall_dk
          have hcs_dk : CalleeSavedPreserved _ _ := ‹_›
          have hs_dk := msgCSavedRegs_after_call hs2 hcs_dk
          generalize hmid_def :
              (b2Atom ++ [26#8]) ++ encodeVarint (BitVec.ofNat 64 u.dk.length) = midDk
          have hmid_fit : midDk.length + u.dk.length ≤ cap := by
            rw [← hmid_def]; rw [he3] at hbs2_le
            simp at hbs2_le ⊢; omega
          sym_open_inv SpqrByteVecCapOwn as ⟨_, hmid_le, _, _, _⟩
          simp only [hc0, ↓reduceIte]
          sym_steps; sym_branch hhi_dk
          · exfalso
            have hlt := (bv64_sub_lt_iff hmid_le hcap63 (by omega : u.dk.length < 2 ^ 63)).mp
              (by simpa using hhi_dk)
            omega
          · rw [vecElemTail_pos block dkPtr dq dkCap u.dk (by omega)]
            rw [uninit_split_at bufPtr midDk.length u.dk.length cap hmid_fit hbufBd]
            sym_steps
            have hm_dk := hmemcpy u.dk
            have hpure_mdk :
                u.dk.length = (BitVec.ofNat 64 u.dk.length).toNat ∧
                (bufPtr + BitVec.ofNat 64 midDk.length).toNat +
                  (BitVec.ofNat 64 u.dk.length).toNat ≤ 2 ^ 64 ∧
                dkPtr.toNat + (BitVec.ofNat 64 u.dk.length).toNat ≤ 2 ^ 64 := by
              have hv64 : u.dk.length < 2 ^ 64 := by omega
              have hm64 : midDk.length < 2 ^ 64 := by omega
              have hadd : (bufPtr + BitVec.ofNat 64 midDk.length).toNat =
                  bufPtr.toNat + midDk.length := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64,
                  Nat.mod_eq_of_lt (by omega : bufPtr.toNat + midDk.length < 2 ^ 64)]
              refine ⟨?_, ?_, ?_⟩
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]
              · rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
            sym_call hm_dk
            have hcs_mdk : CalleeSavedPreserved _ _ := ‹_›
            have hs_mdk := msgCSavedRegs_after_call hs_dk hcs_mdk
            sym_open_inv as ⟨_⟩
            sym_steps to 0x108
            have hpts := ptsTo_append_at bufPtr midDk u.dk (by omega)
            sep_rw [Entails.of_eq hpts]
            rw [bv64_add_ofNat midDk.length u.dk.length]
            have hbs3_eq : midDk ++ u.dk = bs3 := by
              simp [bs3, ← hb2_gen, ← hmid_def, he3, List.append_assoc]
            have hml : bs3.length = midDk.length + u.dk.length := by
              rw [← hbs3_eq, List.length_append]
            rw [← hml, hbs3_eq]
            have htail_eq := (vecElemTail_pos block dkPtr dq dkCap u.dk (by omega)).symm
            sep_rw [Entails.of_eq htail_eq]
            have hdk_pack := pack_vec_elem block msgPtr dkPtr dq dkCap u.dk
              hdk24 hdk_le hdk63 hdkNe hdkBd
            sep_rw [hdk_pack]
            have hcap_close := pack_byteVecCapOwn vecPtr bufPtr cap bs3
              hpos_cap hvec24 (by omega) hcap63 hbufNe hbufBd
            sep_rw [hcap_close]
            apply reaches_perm_after_2
            · exact h_at_108 (msgCSavedRegs_step hs_mdk) rfl rfl
            · dsimp only [MsgCStackFrame]; sep_perm
    intro r3 hs3 hx19_3 hx20_3
    -- Field 4 (ct1 : Vec<u8> at +0x18, tag 4 = 0x22) -> epilogue -> ret
    dsimp only [MsgCStackFrame]
    have hsp3 := hs3.1
    conv => arg 3; arg 2; arg 1; rw [show r3 = { r3 with
        x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
      cases r3; dsimp at hx19_3 hx20_3 hsp3; subst hx19_3 hx20_3 hsp3; rfl]
    rw [unpack_vec_elem block (msgPtr + 0x18#64) dq u.ct1]
    sym_open_inv as ⟨ctCap, ctPtr, hct24, hct_le, hct63, hctNe, hctBd⟩
    have hoff20 : (msgPtr + 0x18#64) + 8#64 = msgPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    have hoff28 : (msgPtr + 0x18#64) + 16#64 = msgPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    rw [hoff20, hoff28]
    sym_steps; sym_branch hcbz_ct
    · have hlen0 : u.ct1.length = 0 :=
        (bv64_ofNat_eq_zero_iff (by omega : u.ct1.length < 2 ^ 64)).mp (by simpa using hcbz_ct)
      have hctnil : u.ct1 = [] := List.eq_nil_of_length_eq_zero hlen0
      sym_steps
      have hcs_fields := hs3.2; cases hcs_fields
      sym_stack_free
      sym_ret
      refine Entails.trans ?_ (Carbon.bupd_intro _)
      rw [← hoff20, ← hoff28]
      have hct_pack := pack_vec_elem block (msgPtr + 0x18#64) ctPtr dq ctCap u.ct1
        hct24 hct_le hct63 hctNe hctBd
      sep_rw [hct_pack]
      have hu_close :
          (SpqrByteVecOwn block msgPtr dq u.dk ∗
            SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x60#64) dq u.epoch) ⊢
          UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u :=
        pure_sepConj_intro_left hmsg104 (by sep_perm)
      sep_rw [hu_close]
      have hb_final : bs3 =
          bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
        have : bs3 = bs4 := by simp [bs4, hctnil, encodeBytesField_nil]
        exact this.trans hbs4_eq
      rw [hb_final]
      sep_frame
    · have hct_pos : 1 ≤ u.ct1.length :=
        (bv64_ofNat_ne_zero_iff (by omega : u.ct1.length < 2 ^ 64)).mp (by simpa using hcbz_ct)
      have he4 : encodeBytesField 4#32 u.ct1 =
          [34#8] ++ encodeVarint (BitVec.ofNat 64 u.ct1.length) ++ u.ct1 := by
        rw [encodeBytesField_pos hct_pos]; rfl
      have hv_pos := encodeVarint_len_pos (BitVec.ofNat 64 u.ct1.length)
      have hbs3_lt : bs3.length < cap := by
        rw [he4] at hbs3_le; simp [List.length_append] at hbs3_le; omega
      generalize hb3_gen : bs3 = b3Atom
      rw [hb3_gen] at hbs3_lt hbs3_le
      sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
      simp only [hc0, ↓reduceIte]
      sym_steps; sym_branch hbeq_ct
      · exfalso
        exact bv64_cap_ne_len hbs3_lt (by omega) (by simpa using hbeq_ct)
      · rw [uninit_split_at bufPtr b3Atom.length 1 cap (by omega) hbufBd]
        sym_steps
        rw [bv64_ofNat_add_one (by omega : b3Atom.length + 1 < 2 ^ 64)]
        sep_rw [store_byte_cap_close vecPtr bufPtr cap b3Atom 34#8
          hvec24 (by omega) hcap63 hbufNe hbufBd]
        have hcall_ct := prost_encode_varint_cap_atom_ok (onExit := onExit)
          (BitVec.ofNat 64 u.ct1.length) vecPtr bufPtr cap (b3Atom ++ [34#8]) hvarint
        have hfit_ct :
            b3Atom.length + 1 + (encodeVarint (BitVec.ofNat 64 u.ct1.length)).length ≤ cap := by
          rw [he4] at hbs3_le; simp at hbs3_le; omega
        sym_call hcall_ct
        have hcs_ct : CalleeSavedPreserved _ _ := ‹_›
        have hs_ct := msgCSavedRegs_after_call hs3 hcs_ct
        generalize hmid_def :
            (b3Atom ++ [34#8]) ++ encodeVarint (BitVec.ofNat 64 u.ct1.length) = midCt
        have hmid_fit : midCt.length + u.ct1.length ≤ cap := by
          rw [← hmid_def]; rw [he4] at hbs3_le
          simp at hbs3_le ⊢; omega
        sym_open_inv SpqrByteVecCapOwn as ⟨_, hmid_le, _, _, _⟩
        simp only [hc0, ↓reduceIte]
        sym_steps; sym_branch hhi_ct
        · exfalso
          have hlt := (bv64_sub_lt_iff hmid_le hcap63 (by omega : u.ct1.length < 2 ^ 63)).mp
            (by simpa using hhi_ct)
          omega
        · rw [vecElemTail_pos block ctPtr dq ctCap u.ct1 (by omega)]
          rw [uninit_split_at bufPtr midCt.length u.ct1.length cap hmid_fit hbufBd]
          sym_steps
          have hm_ct := hmemcpy u.ct1
          have hpure_mct :
              u.ct1.length = (BitVec.ofNat 64 u.ct1.length).toNat ∧
              (bufPtr + BitVec.ofNat 64 midCt.length).toNat +
                (BitVec.ofNat 64 u.ct1.length).toNat ≤ 2 ^ 64 ∧
              ctPtr.toNat + (BitVec.ofNat 64 u.ct1.length).toNat ≤ 2 ^ 64 := by
            have hv64 : u.ct1.length < 2 ^ 64 := by omega
            have hm64 : midCt.length < 2 ^ 64 := by omega
            have hadd : (bufPtr + BitVec.ofNat 64 midCt.length).toNat =
                bufPtr.toNat + midCt.length := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64,
                Nat.mod_eq_of_lt (by omega : bufPtr.toNat + midCt.length < 2 ^ 64)]
            refine ⟨?_, ?_, ?_⟩
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]
            · rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
          sym_call hm_ct
          have hcs_mct : CalleeSavedPreserved _ _ := ‹_›
          have hs_mct := msgCSavedRegs_after_call hs_ct hcs_mct
          sym_open_inv as ⟨_⟩
          sym_steps
          have hcs_fields := hs_mct.2; cases hcs_fields
          sym_stack_free
          sym_ret
          refine Entails.trans ?_ (Carbon.bupd_intro _)
          have hpts := ptsTo_append_at bufPtr midCt u.ct1 (by omega)
          sep_rw [Entails.of_eq hpts]
          rw [bv64_add_ofNat midCt.length u.ct1.length]
          have hb_final : midCt ++ u.ct1 =
              bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
            have : midCt ++ u.ct1 = bs4 := by
              simp [bs4, ← hb3_gen, ← hmid_def, he4, List.append_assoc]
            exact this.trans hbs4_eq
          have hml : (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u).length =
              midCt.length + u.ct1.length := by
            rw [← hb_final, List.length_append]
          rw [← hml, hb_final, ← hoff20, ← hoff28]
          have htail_eq := (vecElemTail_pos block ctPtr dq ctCap u.ct1 (by omega)).symm
          sep_rw [Entails.of_eq htail_eq]
          have hct_pack := pack_vec_elem block (msgPtr + 0x18#64) ctPtr dq ctCap u.ct1
            hct24 hct_le hct63 hctNe hctBd
          sep_rw [hct_pack]
          have hu_close :
              (SpqrByteVecOwn block msgPtr dq u.dk ∗
                SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
                OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
                ptsToU64 (msgPtr + 0x60#64) dq u.epoch) ⊢
              UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u :=
            pure_sepConj_intro_left hmsg104 (by sep_perm)
          sep_rw [hu_close]
          have hcap_close := pack_byteVecCapOwn vecPtr bufPtr cap
            (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)
            hpos_cap hvec24 (by rw [hml]; exact hmid_fit) hcap63 hbufNe hbufBd
          sep_rw [hcap_close]
          sep_frame

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase
