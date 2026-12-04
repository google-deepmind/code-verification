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
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase

/-!
# SPQR v1.6.0 `unchunked::Ct1Sent::encode` (`ProtoEncodeMsgC`)

Proves the pre-reserved `AbiCallOk` contract for `prost::encoding::message::encode` on
`pqrpb::v1_state::unchunked::Ct1Sent` (`msgEncUcCt1SentAtom`, hardcoded tag `1#32`) for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgC

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 StackBelow regsOwn Reaches
  sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeKey encodeUint64Field encodeBytesField
  encodeMessage encodeOptMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedCt1SentPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encLenUcCt1SentAtom msgEncAuthenticatorAtom msgEncUcCt1SentAtom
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
  unpack_vec_elem vecElemTail_pos pack_vec_elem pack_byteVecCapOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (
  ctx_code_encode_varint bv64_cap_ne_len encodeKey_pos encodeMessage_len_eq
  reaches_cap_bounds store_byte_cap_close
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase (
  ctx_code_msg_uc_ct1 encodeUint64Field_zero encodeUint64Field_nonzero
  encodeBytesField_nil encodeBytesField_pos cmn_one_ofNat_eq_zero_false reaches_perm_after_1
  MsgCSavedRegs msgCSavedRegs_step msgCSavedRegs_after_call msgCSavedRegs_epilogue
  MsgCStackFrame
)

/-! ## 1. `unchunked::Ct1Sent::encode` (`prost_msg_encode_uc_ct1_sent_cap_with_deps_ok`) -/

private theorem ct1_sent_tail_at_174
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {rb r4 : MachineRegs}
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs bs4 : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat)
    (hpos_cap : 1 ≤ cap) (hc0 : cap ≠ 0)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap63 : cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hmsg128 : msgPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hbs4_le : bs4.length + (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hbs5_eq : bs4 ++ encodeBytesField 5#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
    (hs4 : MsgCSavedRegs rb r4) (hx19_4 : r4.x19 = vecPtr) (hx20_4 : r4.x20 = msgPtr) :
    Reaches onExit (pl.atomAddr msgEncUcCt1SentAtom.id + 0x174#64)
      (ctx ∗ regsOwn r4 ∗ MsgCStackFrame rb 112 ∗
        SpqrByteVecOwn block msgPtr dq u.hdr ∗
        SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
        SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
        OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
        ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs4)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 176 ∗
          (UnchunkedCt1SentPBOwn block msgPtr dq u ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap
              (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u))) := by
  have hcode := ctx_code_msg_uc_ct1 hctx
  have hvarint := ctx_code_encode_varint hctx
  have hv1ac := veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (off := 0x1ac)
  have hv1d4 := veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (off := 0x1d4)
  dsimp only [MsgCStackFrame]
  have hsp4 := hs4.1
  conv => arg 3; arg 2; arg 1; rw [show r4 = { r4 with
      x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
    cases r4; dsimp at hx19_4 hx20_4 hsp4; subst hx19_4 hx20_4 hsp4; rfl]
  rw [unpack_vec_elem block (msgPtr + 0x30#64) dq u.ct1]
  sym_open_inv as ⟨ctCap, ctPtr, hct24, hct_le, hct63, hctNe, hctBd⟩
  have hoff38 : (msgPtr + 0x30#64) + 8#64 = msgPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
  have hoff40 : (msgPtr + 0x30#64) + 16#64 = msgPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
  rw [hoff38, hoff40]
  sym_steps; sym_branch hcbz_ct
  · have hlen0 : u.ct1.length = 0 :=
      (bv64_ofNat_eq_zero_iff (by omega : u.ct1.length < 2 ^ 64)).mp (by simpa using hcbz_ct)
    have hctnil : u.ct1 = [] := List.eq_nil_of_length_eq_zero hlen0
    sym_steps
    have hcs_fields := hs4.2; cases hcs_fields
    sym_stack_free
    sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _)
    rw [← hoff38, ← hoff40]
    have hct_pack := pack_vec_elem block (msgPtr + 0x30#64) ctPtr dq ctCap u.ct1
      hct24 hct_le hct63 hctNe hctBd
    sep_rw [hct_pack]
    have hu_close :
        (SpqrByteVecOwn block msgPtr dq u.hdr ∗
          SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
          SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
          ptsToU64 (msgPtr + 0x78#64) dq u.epoch) ⊢
        UnchunkedCt1SentPBOwn block msgPtr dq u :=
      pure_sepConj_intro_left hmsg128 (by sep_perm)
    sep_rw [hu_close]
    have hb_final : bs4 =
        bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      have : bs4 = bs4 ++ encodeBytesField 5#32 u.ct1 := by
        simp [hctnil, encodeBytesField_nil]
      exact this.trans hbs5_eq
    rw [hb_final]
    sep_frame
  · have hct_pos : 1 ≤ u.ct1.length :=
      (bv64_ofNat_ne_zero_iff (by omega : u.ct1.length < 2 ^ 64)).mp (by simpa using hcbz_ct)
    have he5 : encodeBytesField 5#32 u.ct1 =
        [42#8] ++ encodeVarint (BitVec.ofNat 64 u.ct1.length) ++ u.ct1 := by
      rw [encodeBytesField_pos hct_pos]; rfl
    have hv_pos := encodeVarint_len_pos (BitVec.ofNat 64 u.ct1.length)
    have hbs4_lt : bs4.length < cap := by
      rw [he5] at hbs4_le; simp [List.length_append] at hbs4_le; omega
    sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
    simp only [hc0, ↓reduceIte]
    sym_steps; sym_branch hbeq_ct
    · exfalso
      exact bv64_cap_ne_len hbs4_lt (by omega) (by simpa using hbeq_ct)
    · rw [uninit_split_at bufPtr bs4.length 1 cap (by omega) hbufBd]
      sym_steps
      rw [bv64_ofNat_add_one (by omega : bs4.length + 1 < 2 ^ 64)]
      sep_rw [store_byte_cap_close vecPtr bufPtr cap bs4 42#8
        hvec24 (by omega) hcap63 hbufNe hbufBd]
      have hcall_ct := prost_encode_varint_cap_atom_ok (onExit := onExit)
        (BitVec.ofNat 64 u.ct1.length) vecPtr bufPtr cap (bs4 ++ [42#8]) hvarint
      have hfit_ct :
          bs4.length + 1 + (encodeVarint (BitVec.ofNat 64 u.ct1.length)).length ≤ cap := by
        rw [he5] at hbs4_le; simp at hbs4_le; omega
      sym_call hcall_ct
      have hcs_ct : CalleeSavedPreserved _ _ := ‹_›
      have hs_ct := msgCSavedRegs_after_call hs4 hcs_ct
      generalize hmid_def :
          (bs4 ++ [42#8]) ++ encodeVarint (BitVec.ofNat 64 u.ct1.length) = midCt
      have hmid_fit : midCt.length + u.ct1.length ≤ cap := by
        rw [← hmid_def]; rw [he5] at hbs4_le
        simp at hbs4_le ⊢; omega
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
            bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
          have : midCt ++ u.ct1 = bs4 ++ encodeBytesField 5#32 u.ct1 := by
            simp [← hmid_def, he5, List.append_assoc]
          exact this.trans hbs5_eq
        have hml : (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u).length =
            midCt.length + u.ct1.length := by
          rw [← hb_final, List.length_append]
        rw [← hml, hb_final, ← hoff38, ← hoff40]
        have htail_eq := (vecElemTail_pos block ctPtr dq ctCap u.ct1 (by omega)).symm
        sep_rw [Entails.of_eq htail_eq]
        have hct_pack := pack_vec_elem block (msgPtr + 0x30#64) ctPtr dq ctCap u.ct1
          hct24 hct_le hct63 hctNe hctBd
        sep_rw [hct_pack]
        have hu_close :
            (SpqrByteVecOwn block msgPtr dq u.hdr ∗
              SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
              SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
              OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
              ptsToU64 (msgPtr + 0x78#64) dq u.epoch) ⊢
            UnchunkedCt1SentPBOwn block msgPtr dq u :=
          pure_sepConj_intro_left hmsg128 (by sep_perm)
        sep_rw [hu_close]
        have hcap_close := pack_byteVecCapOwn vecPtr bufPtr cap
          (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
          hpos_cap hvec24 (by rw [hml]; exact hmid_fit) hcap63 hbufNe hbufBd
        sep_rw [hcap_close]
        sep_frame

set_option maxHeartbeats 400000 in
theorem prost_msg_encode_uc_ct1_sent_cap_with_deps_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcCt1SentAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (V1State.Unchunked.Ct1Sent.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x48#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr msgEncUcCt1SentAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) cap bs 176) := by
  have hcode := ctx_code_msg_uc_ct1 hctx
  have hvarint := ctx_code_encode_varint hctx
  have hv44 := veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (off := 0x44)
  have hv4c := veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (off := 0x4c)
  have hv80 := veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (off := 0x80)
  have hv98 := veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (off := 0x98)
  have hvd4 := veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (off := 0xd4)
  have hvfc := veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (off := 0xfc)
  have hv140 := veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (off := 0x140)
  have hv168 := veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (off := 0x168)
  have hv1ac := veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (off := 0x1ac)
  have hv1d4 := veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (off := 0x1d4)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [prostMsgEncodeFixedTagCapSpec]
  refine Reaches.mono_pre
    (show _ ⊢ ⌜rb.x0 = msgPtr ∧ rb.x1 = vecPtr ∧
        bs.length +
          (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u).length ≤ cap⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 176 ∗
        UnchunkedCt1SentPBOwn block msgPtr dq u ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs) by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1, hfit⟩ => ?_)
  have hmsg_len := encodeMessage_len_eq V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u
  have hraw_len_eq :
      (V1State.Unchunked.Ct1Sent.encodeRaw u).length =
        V1State.Unchunked.Ct1Sent.encodedLen u := rfl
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
        V1State.Unchunked.Ct1Sent.encodedLen u < 2 ^ 63 := by
      refine ⟨rfl, ?_⟩
      have : V1State.Unchunked.Ct1Sent.encodedLen u =
        (V1State.Unchunked.Ct1Sent.encodeRaw u).length := rfl
      omega
    sym_call henc_len
    have hcs_len : CalleeSavedPreserved _ _ := ‹_›
    have hs_len := msgCSavedRegs_after_call hs0 hcs_len
    sym_open_inv as ⟨hx0_len⟩
    sym_steps
    have hcall_l := prost_encode_varint_cap_atom_ok (onExit := onExit)
      (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u))
      vecPtr bufPtr cap (bs ++ [10#8]) hvarint
    have hpure_l :
        _ ∧ vecPtr = vecPtr ∧
        bs.length + 1 +
          (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u))).length ≤ cap :=
      ⟨hx0_len, rfl, by rw [hkey1] at hmsg_len; simp at hmsg_len; omega⟩
    sym_call hcall_l
    have hcs_l : CalleeSavedPreserved _ _ := ‹_›
    have hs_l := msgCSavedRegs_after_call hs_len hcs_l
    generalize hbs0_def :
        (bs ++ [10#8]) ++
          encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) = bs0
    let bs1 := bs0 ++ encodeUint64Field 1#32 u.epoch
    let bs2 := bs1 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth
    let bs3 := bs2 ++ encodeBytesField 3#32 u.hdr
    let bs4 := bs3 ++ encodeBytesField 4#32 u.es
    let bs5 := bs4 ++ encodeBytesField 5#32 u.ct1
    have hraw_def : V1State.Unchunked.Ct1Sent.encodeRaw u =
        encodeUint64Field 1#32 u.epoch ++
          encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
          encodeBytesField 3#32 u.hdr ++
          encodeBytesField 4#32 u.es ++
          encodeBytesField 5#32 u.ct1 := rfl
    have hbs5_eq : bs5 =
        bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      simp [bs5, bs4, bs3, bs2, bs1, ← hbs0_def, encodeMessage, hkey1, hraw_def,
        V1State.Unchunked.Ct1Sent.encodedLen, List.append_assoc]
    have hbs5_le : bs5.length ≤ cap := by rw [hbs5_eq, List.length_append]; exact hfit
    have hbs4_le : bs4.length + (encodeBytesField 5#32 u.ct1).length ≤ cap := by
      simpa [bs5, List.length_append] using hbs5_le
    have hbs3_le : bs3.length + (encodeBytesField 4#32 u.es).length ≤ cap := by
      have : bs3.length + (encodeBytesField 4#32 u.es).length ≤ bs4.length := by
        simp [bs4, List.length_append]
      omega
    have hbs2_le : bs2.length + (encodeBytesField 3#32 u.hdr).length ≤ cap := by
      have : bs2.length + (encodeBytesField 3#32 u.hdr).length ≤ bs3.length := by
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
    sym_open_inv [UnchunkedCt1SentPBOwn] as ⟨hmsg128⟩
    -- Join at +0x84 after field 1 (epoch : u64 at +0x78)
    suffices h_at_84 : ∀ {r1 : MachineRegs},
        MsgCSavedRegs rb r1 → r1.x19 = vecPtr → r1.x20 = msgPtr →
        Reaches onExit (pl.atomAddr msgEncUcCt1SentAtom.id + 0x84#64)
          (ctx ∗ regsOwn r1 ∗ MsgCStackFrame rb 112 ∗
            SpqrByteVecOwn block msgPtr dq u.hdr ∗
            SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
            SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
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
    -- Join at +0x9c after field 2 (auth : Option ProtoAuthenticator at +0x48)
    suffices h_at_9c : ∀ {r2 : MachineRegs},
        MsgCSavedRegs rb r2 → r2.x19 = vecPtr → r2.x20 = msgPtr →
        Reaches onExit (pl.atomAddr msgEncUcCt1SentAtom.id + 0x9c#64)
          (ctx ∗ regsOwn r2 ∗ MsgCStackFrame rb 112 ∗
            SpqrByteVecOwn block msgPtr dq u.hdr ∗
            SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
            SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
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
            (ptsToU64 (msgPtr + 0x48#64) dq vecNoneNicheWord ∗
              ptsTo ((msgPtr + 0x48#64) + 8#64) dq tail) ⊢
            OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq none := by
          dsimp only [OptProtoAuthenticatorOwn]
          refine Entails.trans ?_ (sepExists_intro _ tail)
          exact pure_sepConj_intro_left ⟨ha48, htail40⟩ (by sep_perm)
        have hoff50 : (msgPtr + 0x48#64) + 8#64 = msgPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
        rw [hoff50] at hnone_close
        sep_rw [hnone_close]
        have he2 : bs1 = bs2 := by simp [bs2, hopt, encodeOptMessage]
        apply reaches_perm_after_1
        · exact h_at_9c (msgCSavedRegs_step hs1) rfl rfl
        · simp only [hopt, he2, MsgCStackFrame]; sep_perm
      | some a =>
        dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
        sym_open_inv as ⟨ha48⟩
        rw [unpack_vec_elem block (msgPtr + 0x48#64) dq a.rootKey]
        sym_open_inv as ⟨rkCap, rkPtr, hrk24, hrk_le, hrk63, hrkNe, hrkBd⟩
        have hoff_rk8 : (msgPtr + 0x48#64) + 8#64 = msgPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
        have hoff_rk16 : (msgPtr + 0x48#64) + 16#64 = msgPtr + 0x58#64 := by rw [BitVec.add_assoc]; rfl
        rw [hoff_rk8, hoff_rk16]
        sym_steps; sym_branch hcmn
        · exfalso
          have hfalse := cmn_one_ofNat_eq_zero_false hrk63
          simp_all
        · sym_steps
          rw [← hoff_rk8, ← hoff_rk16]
          have hrk_pack := pack_vec_elem block (msgPtr + 0x48#64) rkPtr dq rkCap a.rootKey
            hrk24 hrk_le hrk63 hrkNe hrkBd
          sep_rw [hrk_pack]
          have hauth_pack :
              (SpqrByteVecOwn block (msgPtr + 0x48#64) dq a.rootKey ∗
                SpqrByteVecOwn block ((msgPtr + 0x48#64) + 24#64) dq a.macKey) ⊢
              ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq a := by
            unfold ProtoAuthenticatorOwn
            exact pure_sepConj_intro_left ha48 (by sep_perm)
          sep_rw [hauth_pack]
          have hcall_a := hauth a bs1
          have hpure_a :
              msgPtr + 0x48#64 = msgPtr + 0x48#64 ∧ vecPtr = vecPtr ∧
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
    -- Join at +0x108 after field 3 (hdr : Vec<u8> at +0x00, tag 3 = 0x1a)
    suffices h_at_108 : ∀ {r3 : MachineRegs},
        MsgCSavedRegs rb r3 → r3.x19 = vecPtr → r3.x20 = msgPtr →
        Reaches onExit (pl.atomAddr msgEncUcCt1SentAtom.id + 0x108#64)
          (ctx ∗ regsOwn r3 ∗ MsgCStackFrame rb 112 ∗
            SpqrByteVecOwn block msgPtr dq u.hdr ∗
            SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
            SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap bs3)
          _ by
      dsimp only [MsgCStackFrame]
      have hsp2 := hs2.1
      conv => arg 3; arg 2; arg 1; rw [show r2 = { r2 with
          x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
        cases r2; dsimp at hx19_2 hx20_2 hsp2; subst hx19_2 hx20_2 hsp2; rfl]
      rw [unpack_vec_elem block msgPtr dq u.hdr]
      sym_open_inv as ⟨hdCap, hdPtr, hhd24, hhd_le, hhd63, hhdNe, hhdBd⟩
      sym_steps; sym_branch hcbz_hd
      · have hlen0 : u.hdr.length = 0 :=
          (bv64_ofNat_eq_zero_iff (by omega : u.hdr.length < 2 ^ 64)).mp (by simpa using hcbz_hd)
        have hhdnil : u.hdr = [] := List.eq_nil_of_length_eq_zero hlen0
        have he3 : bs2 = bs3 := by simp [bs3, hhdnil, encodeBytesField_nil]
        have hhd_pack := pack_vec_elem block msgPtr hdPtr dq hdCap u.hdr
          hhd24 hhd_le hhd63 hhdNe hhdBd
        sep_rw [hhd_pack]
        apply reaches_perm_after_1
        · exact h_at_108 (msgCSavedRegs_step hs2) rfl rfl
        · rw [he3]; dsimp only [MsgCStackFrame]; sep_perm
      · have hhd_pos : 1 ≤ u.hdr.length :=
          (bv64_ofNat_ne_zero_iff (by omega : u.hdr.length < 2 ^ 64)).mp (by simpa using hcbz_hd)
        have he3 : encodeBytesField 3#32 u.hdr =
            [26#8] ++ encodeVarint (BitVec.ofNat 64 u.hdr.length) ++ u.hdr := by
          rw [encodeBytesField_pos hhd_pos]; rfl
        have hv_pos := encodeVarint_len_pos (BitVec.ofNat 64 u.hdr.length)
        have hbs2_lt : bs2.length < cap := by
          rw [he3] at hbs2_le; simp [List.length_append] at hbs2_le; omega
        generalize hb2_gen : bs2 = b2Atom
        rw [hb2_gen] at hbs2_lt hbs2_le
        sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
        simp only [hc0, ↓reduceIte]
        sym_steps; sym_branch hbeq_hd
        · exfalso
          exact bv64_cap_ne_len hbs2_lt (by omega) (by simpa using hbeq_hd)
        · rw [uninit_split_at bufPtr b2Atom.length 1 cap (by omega) hbufBd]
          sym_steps
          rw [bv64_ofNat_add_one (by omega : b2Atom.length + 1 < 2 ^ 64)]
          sep_rw [store_byte_cap_close vecPtr bufPtr cap b2Atom 26#8
            hvec24 (by omega) hcap63 hbufNe hbufBd]
          have hcall_hd := prost_encode_varint_cap_atom_ok (onExit := onExit)
            (BitVec.ofNat 64 u.hdr.length) vecPtr bufPtr cap (b2Atom ++ [26#8]) hvarint
          have hfit_hd :
              b2Atom.length + 1 + (encodeVarint (BitVec.ofNat 64 u.hdr.length)).length ≤ cap := by
            rw [he3] at hbs2_le; simp at hbs2_le; omega
          sym_call hcall_hd
          have hcs_hd : CalleeSavedPreserved _ _ := ‹_›
          have hs_hd := msgCSavedRegs_after_call hs2 hcs_hd
          generalize hmid_def :
              (b2Atom ++ [26#8]) ++ encodeVarint (BitVec.ofNat 64 u.hdr.length) = midHd
          have hmid_fit : midHd.length + u.hdr.length ≤ cap := by
            rw [← hmid_def]; rw [he3] at hbs2_le
            simp at hbs2_le ⊢; omega
          sym_open_inv SpqrByteVecCapOwn as ⟨_, hmid_le, _, _, _⟩
          simp only [hc0, ↓reduceIte]
          sym_steps; sym_branch hhi_hd
          · exfalso
            have hlt := (bv64_sub_lt_iff hmid_le hcap63 (by omega : u.hdr.length < 2 ^ 63)).mp
              (by simpa using hhi_hd)
            omega
          · rw [vecElemTail_pos block hdPtr dq hdCap u.hdr (by omega)]
            rw [uninit_split_at bufPtr midHd.length u.hdr.length cap hmid_fit hbufBd]
            sym_steps
            have hm_hd := hmemcpy u.hdr
            have hpure_mhd :
                u.hdr.length = (BitVec.ofNat 64 u.hdr.length).toNat ∧
                (bufPtr + BitVec.ofNat 64 midHd.length).toNat +
                  (BitVec.ofNat 64 u.hdr.length).toNat ≤ 2 ^ 64 ∧
                hdPtr.toNat + (BitVec.ofNat 64 u.hdr.length).toNat ≤ 2 ^ 64 := by
              have hv64 : u.hdr.length < 2 ^ 64 := by omega
              have hm64 : midHd.length < 2 ^ 64 := by omega
              have hadd : (bufPtr + BitVec.ofNat 64 midHd.length).toNat =
                  bufPtr.toNat + midHd.length := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64,
                  Nat.mod_eq_of_lt (by omega : bufPtr.toNat + midHd.length < 2 ^ 64)]
              refine ⟨?_, ?_, ?_⟩
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]
              · rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
            sym_call hm_hd
            have hcs_mhd : CalleeSavedPreserved _ _ := ‹_›
            have hs_mhd := msgCSavedRegs_after_call hs_hd hcs_mhd
            sym_open_inv as ⟨_⟩
            sym_steps to 0x108
            have hpts := ptsTo_append_at bufPtr midHd u.hdr (by omega)
            sep_rw [Entails.of_eq hpts]
            rw [bv64_add_ofNat midHd.length u.hdr.length]
            have hbs3_eq : midHd ++ u.hdr = bs3 := by
              simp [bs3, ← hb2_gen, ← hmid_def, he3, List.append_assoc]
            have hml : bs3.length = midHd.length + u.hdr.length := by
              rw [← hbs3_eq, List.length_append]
            rw [← hml, hbs3_eq]
            have htail_eq := (vecElemTail_pos block hdPtr dq hdCap u.hdr (by omega)).symm
            sep_rw [Entails.of_eq htail_eq]
            have hhd_pack := pack_vec_elem block msgPtr hdPtr dq hdCap u.hdr
              hhd24 hhd_le hhd63 hhdNe hhdBd
            sep_rw [hhd_pack]
            have hcap_close := pack_byteVecCapOwn vecPtr bufPtr cap bs3
              hpos_cap hvec24 (by omega) hcap63 hbufNe hbufBd
            sep_rw [hcap_close]
            apply reaches_perm_after_2
            · exact h_at_108 (msgCSavedRegs_step hs_mhd) rfl rfl
            · dsimp only [MsgCStackFrame]; sep_perm
    intro r3 hs3 hx19_3 hx20_3
    -- Join at +0x174 after field 4 (es : Vec<u8> at +0x18, tag 4 = 0x22)
    suffices h_at_174 : ∀ {r4 : MachineRegs},
        MsgCSavedRegs rb r4 → r4.x19 = vecPtr → r4.x20 = msgPtr →
        Reaches onExit (pl.atomAddr msgEncUcCt1SentAtom.id + 0x174#64)
          (ctx ∗ regsOwn r4 ∗ MsgCStackFrame rb 112 ∗
            SpqrByteVecOwn block msgPtr dq u.hdr ∗
            SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
            SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap bs4)
          _ by
      dsimp only [MsgCStackFrame]
      have hsp3 := hs3.1
      conv => arg 3; arg 2; arg 1; rw [show r3 = { r3 with
          x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
        cases r3; dsimp at hx19_3 hx20_3 hsp3; subst hx19_3 hx20_3 hsp3; rfl]
      rw [unpack_vec_elem block (msgPtr + 0x18#64) dq u.es]
      sym_open_inv as ⟨esCap, esPtr, hes24, hes_le, hes63, hesNe, hesBd⟩
      have hoff20 : (msgPtr + 0x18#64) + 8#64 = msgPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      have hoff28 : (msgPtr + 0x18#64) + 16#64 = msgPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
      rw [hoff20, hoff28]
      sym_steps; sym_branch hcbz_es
      · have hlen0 : u.es.length = 0 :=
          (bv64_ofNat_eq_zero_iff (by omega : u.es.length < 2 ^ 64)).mp (by simpa using hcbz_es)
        have hesnil : u.es = [] := List.eq_nil_of_length_eq_zero hlen0
        have he4 : bs3 = bs4 := by simp [bs4, hesnil, encodeBytesField_nil]
        rw [← hoff20, ← hoff28]
        have hes_pack := pack_vec_elem block (msgPtr + 0x18#64) esPtr dq esCap u.es
          hes24 hes_le hes63 hesNe hesBd
        sep_rw [hes_pack]
        apply reaches_perm_after_1
        · exact h_at_174 (msgCSavedRegs_step hs3) rfl rfl
        · rw [he4]; dsimp only [MsgCStackFrame]; sep_perm
      · have hes_pos : 1 ≤ u.es.length :=
          (bv64_ofNat_ne_zero_iff (by omega : u.es.length < 2 ^ 64)).mp (by simpa using hcbz_es)
        have he4 : encodeBytesField 4#32 u.es =
            [34#8] ++ encodeVarint (BitVec.ofNat 64 u.es.length) ++ u.es := by
          rw [encodeBytesField_pos hes_pos]; rfl
        have hv_pos := encodeVarint_len_pos (BitVec.ofNat 64 u.es.length)
        have hbs3_lt : bs3.length < cap := by
          rw [he4] at hbs3_le; simp [List.length_append] at hbs3_le; omega
        generalize hb3_gen : bs3 = b3Atom
        rw [hb3_gen] at hbs3_lt hbs3_le
        sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
        simp only [hc0, ↓reduceIte]
        sym_steps; sym_branch hbeq_es
        · exfalso
          exact bv64_cap_ne_len hbs3_lt (by omega) (by simpa using hbeq_es)
        · rw [uninit_split_at bufPtr b3Atom.length 1 cap (by omega) hbufBd]
          sym_steps
          rw [bv64_ofNat_add_one (by omega : b3Atom.length + 1 < 2 ^ 64)]
          sep_rw [store_byte_cap_close vecPtr bufPtr cap b3Atom 34#8
            hvec24 (by omega) hcap63 hbufNe hbufBd]
          have hcall_es := prost_encode_varint_cap_atom_ok (onExit := onExit)
            (BitVec.ofNat 64 u.es.length) vecPtr bufPtr cap (b3Atom ++ [34#8]) hvarint
          have hfit_es :
              b3Atom.length + 1 + (encodeVarint (BitVec.ofNat 64 u.es.length)).length ≤ cap := by
            rw [he4] at hbs3_le; simp at hbs3_le; omega
          sym_call hcall_es
          have hcs_es : CalleeSavedPreserved _ _ := ‹_›
          have hs_es := msgCSavedRegs_after_call hs3 hcs_es
          generalize hmid_def :
              (b3Atom ++ [34#8]) ++ encodeVarint (BitVec.ofNat 64 u.es.length) = midEs
          have hmid_fit : midEs.length + u.es.length ≤ cap := by
            rw [← hmid_def]; rw [he4] at hbs3_le
            simp at hbs3_le ⊢; omega
          sym_open_inv SpqrByteVecCapOwn as ⟨_, hmid_le, _, _, _⟩
          simp only [hc0, ↓reduceIte]
          sym_steps; sym_branch hhi_es
          · exfalso
            have hlt := (bv64_sub_lt_iff hmid_le hcap63 (by omega : u.es.length < 2 ^ 63)).mp
              (by simpa using hhi_es)
            omega
          · rw [vecElemTail_pos block esPtr dq esCap u.es (by omega)]
            rw [uninit_split_at bufPtr midEs.length u.es.length cap hmid_fit hbufBd]
            sym_steps
            have hm_es := hmemcpy u.es
            have hpure_mes :
                u.es.length = (BitVec.ofNat 64 u.es.length).toNat ∧
                (bufPtr + BitVec.ofNat 64 midEs.length).toNat +
                  (BitVec.ofNat 64 u.es.length).toNat ≤ 2 ^ 64 ∧
                esPtr.toNat + (BitVec.ofNat 64 u.es.length).toNat ≤ 2 ^ 64 := by
              have hv64 : u.es.length < 2 ^ 64 := by omega
              have hm64 : midEs.length < 2 ^ 64 := by omega
              have hadd : (bufPtr + BitVec.ofNat 64 midEs.length).toNat =
                  bufPtr.toNat + midEs.length := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64,
                  Nat.mod_eq_of_lt (by omega : bufPtr.toNat + midEs.length < 2 ^ 64)]
              refine ⟨?_, ?_, ?_⟩
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]
              · rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
            sym_call hm_es
            have hcs_mes : CalleeSavedPreserved _ _ := ‹_›
            have hs_mes := msgCSavedRegs_after_call hs_es hcs_mes
            sym_open_inv as ⟨_⟩
            sym_steps to 0x174
            have hpts := ptsTo_append_at bufPtr midEs u.es (by omega)
            sep_rw [Entails.of_eq hpts]
            rw [bv64_add_ofNat midEs.length u.es.length]
            have hbs4_eq : midEs ++ u.es = bs4 := by
              simp [bs4, ← hb3_gen, ← hmid_def, he4, List.append_assoc]
            have hml : bs4.length = midEs.length + u.es.length := by
              rw [← hbs4_eq, List.length_append]
            rw [← hml, hbs4_eq, ← hoff20, ← hoff28]
            have htail_eq := (vecElemTail_pos block esPtr dq esCap u.es (by omega)).symm
            sep_rw [Entails.of_eq htail_eq]
            have hes_pack := pack_vec_elem block (msgPtr + 0x18#64) esPtr dq esCap u.es
              hes24 hes_le hes63 hesNe hesBd
            sep_rw [hes_pack]
            have hcap_close := pack_byteVecCapOwn vecPtr bufPtr cap bs4
              hpos_cap hvec24 (by omega) hcap63 hbufNe hbufBd
            sep_rw [hcap_close]
            apply reaches_perm_after_2
            · exact h_at_174 (msgCSavedRegs_step hs_mes) rfl rfl
            · dsimp only [MsgCStackFrame]; sep_perm
    intro r4 hs4 hx19_4 hx20_4
    exact ct1_sent_tail_at_174 block msgPtr vecPtr bufPtr dq u cap bs bs4
      hpl hctx hmemcpy hsp (by omega) hpos_cap hc0 hvec24 hcap63 hbufNe hbufBd
      hmsg128 hbs4_le hbs5_eq hs4 hx19_4 hx20_4

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgC
