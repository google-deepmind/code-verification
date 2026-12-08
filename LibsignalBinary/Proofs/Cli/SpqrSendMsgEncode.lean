/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVarint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePoly -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase

/-! # SPQR `unchunked::Ct1Sent::encode` & Umbrella Exports (`Cli.SpqrSendMsgEncode`) — [LibsignalBinary](../../../README.md) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsToU64 StackBelow regsOwn Reaches pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeKey encodeUint64Field
  encodeBytesField encodeMessage encodeOptMessage)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx
  encLenCt1SentAtom msgEncCt1SentAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn ProtoAuthenticatorOwn
  reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (OptProtoAuthenticatorOwn UnchunkedCt1SentPBOwn
  SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (bv64_ofNat_add_one bv64_cap_ne_len
  encodeVarint_len_pos uninit_split_at ratchet_encode_varint_cap_code_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (ctx_memcpy_uninit_ok bv64_ofNat_eq_zero_iff
  bv64_ofNat_ne_zero_iff bv64_sub_lt_iff reaches_perm_after_2 unpack_vec_elem
  vecElemTail_pos pack_vec_elem)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (prostEncodedLenSpec
  prostMsgEncodeFixedTagCapSpec encodeBytesField_nil ctx_encode_varint)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (msg_enc_authenticator_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec (reaches_cap_bounds store_byte_cap_close)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc (ctx_code_msg_uc_ct1 encodeUint64Field_zero
  encodeUint64Field_nonzero encodeBytesField_pos MsgCStackFrame memcpy_cap_bounds
  opt_auth_none_close opt_auth_some_pack uc_bytes_append_cap_close)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (encodeKey_pos encodeMessage_len_eq)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase (reaches_perm_after_1 MsgCSavedRegs
  msgCSavedRegs_step msgCSavedRegs_after_call)

export LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec
  ratchet_encode_varint_cap_code_ok ratchet_encode_varint_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (prostBytesEncodeRepeatedCapSpec
  ratchet_bytes_encode_repeated_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (prostEncodedLenSpec
  prostMsgEncodeChainParamsCapSpec prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec
  msg_enc_chain_params_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (msg_enc_authenticator_cap_atom_ok
  msg_enc_epoch_direction_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec (msg_enc_poly_decoder_cap_atom_ok
  msg_enc_proto_poly_decoder_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePoly (msg_enc_poly_encoder_cap_atom_ok
  msg_enc_proto_poly_encoder_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc (msg_enc_ek_sent_ct1_received_cap_atom_ok)

/-! ## 1. `unchunked::Ct1Sent::encode` (`msg_enc_ct1_sent_cap_atom_ok`) -/

set_option hygiene false in
local macro "step_ct1_bytes_nonzero_prefix" tag:term "," tagByte:term "," vField:term ","
    curBs:ident "," hcurLe:ident "," hsCur:ident "," srcPtr:ident "," srcCap:ident ","
    midId:ident "," hsMId:ident : tactic =>
  `(tactic| (
    have hv_pos : 1 ≤ ($vField).length :=
      (bv64_ofNat_ne_zero_iff (by omega : ($vField).length < 2 ^ 64)).mp (by simpa using hcbz_v)
    have hfield_eq : encodeBytesField $tag ($vField) =
        [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($vField).length) ++ ($vField) := by
      rw [encodeBytesField_pos hv_pos]; rfl
    have hvar_pos := encodeVarint_len_pos (BitVec.ofNat 64 ($vField).length)
    have hcur_lt : ($curBs).length < cap := by
      rw [hfield_eq] at $hcurLe:ident; simp [List.length_append] at $hcurLe:ident; omega
    sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩; simp only [hc0, ↓reduceIte]
    sym_steps; sym_branch hbeq_v
    · exfalso; exact bv64_cap_ne_len hcur_lt hcap63 hbeq_v
    rw [uninit_split_at bufPtr ($curBs).length 1 cap (by omega) hbufBd]
    sym_steps; rw [bv64_ofNat_add_one (by omega : ($curBs).length + 1 < 2 ^ 64)]
    sep_rw [store_byte_cap_close vecPtr bufPtr cap $curBs $tagByte hvec24 (by omega) hcap63 hbufNe hbufBd]
    have hcall_v := ratchet_encode_varint_cap_code_ok (onExit := onExit)
      (BitVec.ofNat 64 ($vField).length) vecPtr bufPtr cap ($curBs ++ [$tagByte]) hvarint
    have hfit_v : ($curBs).length + 1 + (encodeVarint (BitVec.ofNat 64 ($vField).length)).length ≤ cap := by
      rw [hfield_eq] at $hcurLe:ident; simp at $hcurLe:ident; omega
    sym_call hcall_v
    have hs_v := msgCSavedRegs_after_call $hsCur ‹CalleeSavedPreserved _ _›
    generalize hmid_def : ($curBs ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($vField).length) = $midId
    have hmid_fit : ($midId).length + ($vField).length ≤ cap := by
      rw [← hmid_def]; rw [hfield_eq] at $hcurLe:ident; simp at $hcurLe:ident ⊢; omega
    sym_open_inv SpqrByteVecCapOwn as ⟨_, hmid_le, _, _, _⟩; simp only [hc0, ↓reduceIte]
    sym_steps; sym_branch hhi_v
    · exfalso
      have hlt := (bv64_sub_lt_iff hmid_le hcap63 (by omega : ($vField).length < 2 ^ 63)).mp
        (by simpa using hhi_v)
      omega
    rw [vecElemTail_pos block $srcPtr dq $srcCap ($vField) (by omega)]
    rw [uninit_split_at bufPtr ($midId).length ($vField).length cap hmid_fit hbufBd]
    sym_steps
    have hm_v := ctx_memcpy_uninit_ok (onExit := onExit) dq ($vField) hpl hctx
    have hpure_mv := memcpy_cap_bounds hv_pos hmid_fit hcap63 hbufBd (by omega : ($srcPtr).toNat + ($vField).length ≤ 2 ^ 64)
    sym_call hm_v
    have $hsMId := msgCSavedRegs_after_call hs_v ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨_⟩))

private theorem close_ct1_pb (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (hmsg128 : msgPtr.toNat + 0x80 ≤ 2 ^ 64) :
    (SpqrByteVecOwn block msgPtr dq u.hdr ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
      SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗ ptsToU64 (msgPtr + 0x78#64) dq u.epoch) ⊢
    UnchunkedCt1SentPBOwn block msgPtr dq u :=
  pure_sepConj_intro_left hmsg128 (by sep_perm)

private theorem ct1_sent_tail_at_174
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rb r4 : MachineRegs}
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs bs4 : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat) (hpos_cap : 1 ≤ cap) (hc0 : cap ≠ 0)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap63 : cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64) (hmsg128 : msgPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hbs4_le : bs4.length + (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hbs5_eq : bs4 ++ encodeBytesField 5#32 u.ct1 = bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
    (hs4 : MsgCSavedRegs rb r4) (hx19_4 : r4.x19 = vecPtr) (hx20_4 : r4.x20 = msgPtr) :
    Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x174#64)
      (ctx ∗ regsOwn r4 ∗ MsgCStackFrame rb 112 ∗ SpqrByteVecOwn block msgPtr dq u.hdr ∗
        SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗ SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
        OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗ ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs4)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 176 ∗
        (UnchunkedCt1SentPBOwn block msgPtr dq u ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u))) := by
  have hcode := ctx_code_msg_uc_ct1 hctx; have hvarint := ctx_encode_varint hctx
  have _hv1ac := hpl.no_veneers msgEncCt1SentAtom.id 0x1ac
  have _hv1d4 := hpl.no_veneers msgEncCt1SentAtom.id 0x1d4
  dsimp only [MsgCStackFrame]; have hsp4 := hs4.1
  conv => arg 3; arg 2; arg 1; rw [show r4 = { r4 with x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
    cases r4; dsimp at hx19_4 hx20_4 hsp4; subst hx19_4 hx20_4 hsp4; rfl]
  rw [unpack_vec_elem block (msgPtr + 0x30#64) dq u.ct1]
  sym_open_inv as ⟨ctCap, ctPtr, hct24, hct_le, hct63, hctNe, hctBd⟩
  have hoff38 : (msgPtr + 0x30#64) + 8#64 = msgPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
  have hoff40 : (msgPtr + 0x30#64) + 16#64 = msgPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
  rw [hoff38, hoff40]; sym_steps; sym_branch hcbz_v
  · have hctnil : u.ct1 = [] := List.eq_nil_of_length_eq_zero
      ((bv64_ofNat_eq_zero_iff (by omega : u.ct1.length < 2 ^ 64)).mp (by simpa using hcbz_v))
    sym_steps; have hcs_fields := hs4.2; cases hcs_fields; sym_stack_free; sym_ret
    refine Entails.trans ?_ (AtomSep.bupd_intro _); rw [← hoff38, ← hoff40]
    sep_rw [pack_vec_elem block (msgPtr + 0x30#64) ctPtr dq ctCap u.ct1 hct24 hct_le hct63 hctNe hctBd]
    sep_rw [close_ct1_pb block msgPtr dq u hmsg128]
    rw [show bs4 = bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u by
      simpa [hctnil, encodeBytesField_nil] using hbs5_eq]
    sep_frame
  · step_ct1_bytes_nonzero_prefix 5#32, 42#8, u.ct1, bs4, hbs4_le, hs4, ctPtr, ctCap, midCt, hs_mct
    sym_steps; have hcs_fields := hs_mct.2; cases hcs_fields; sym_stack_free; sym_ret
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    sep_rw [uc_bytes_append_cap_close vecPtr bufPtr cap midCt u.ct1 hpos_cap hvec24 hmid_fit hcap63 hbufNe hbufBd]
    rw [show midCt ++ u.ct1 = bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u by
      have : midCt ++ u.ct1 = bs4 ++ encodeBytesField 5#32 u.ct1 := by simp [← hmid_def, hfield_eq, List.append_assoc]
      exact this.trans hbs5_eq, ← hoff38, ← hoff40]
    sep_rw [Entails.of_eq (vecElemTail_pos block ctPtr dq ctCap u.ct1 (by omega)).symm]
    sep_rw [pack_vec_elem block (msgPtr + 0x30#64) ctPtr dq ctCap u.ct1 hct24 hct_le hct63 hctNe hctBd]
    sep_rw [close_ct1_pb block msgPtr dq u hmsg128]
    sep_frame

private theorem ct1_sent_mid_at_108
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rb r3 : MachineRegs}
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs bs3 : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat) (hpos_cap : 1 ≤ cap) (hc0 : cap ≠ 0)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap63 : cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64) (hmsg128 : msgPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hbs3_le : bs3.length + (encodeBytesField 4#32 u.es).length ≤ cap)
    (hbs4_le : (bs3 ++ encodeBytesField 4#32 u.es).length + (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hbs5_eq : (bs3 ++ encodeBytesField 4#32 u.es) ++ encodeBytesField 5#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
    (hs3 : MsgCSavedRegs rb r3) (hx19_3 : r3.x19 = vecPtr) (hx20_3 : r3.x20 = msgPtr) :
    Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x108#64)
      (ctx ∗ regsOwn r3 ∗ MsgCStackFrame rb 112 ∗ SpqrByteVecOwn block msgPtr dq u.hdr ∗
        SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗ SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
        OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗ ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs3)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 176 ∗
        (UnchunkedCt1SentPBOwn block msgPtr dq u ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u))) := by
  have hcode := ctx_code_msg_uc_ct1 hctx; have hvarint := ctx_encode_varint hctx
  have _hv140 := hpl.no_veneers msgEncCt1SentAtom.id 0x140
  have _hv168 := hpl.no_veneers msgEncCt1SentAtom.id 0x168
  let bs4 := bs3 ++ encodeBytesField 4#32 u.es
  have h_at_174 : ∀ {r4 : MachineRegs}, MsgCSavedRegs rb r4 → r4.x19 = vecPtr → r4.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x174#64)
        (ctx ∗ regsOwn r4 ∗ MsgCStackFrame rb 112 ∗ SpqrByteVecOwn block msgPtr dq u.hdr ∗
          SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗ SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗ ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap bs4) _ :=
    fun hs4 hx19_4 hx20_4 => ct1_sent_tail_at_174 block msgPtr vecPtr bufPtr dq u cap bs bs4
      hpl hctx hsp hsp_bound hpos_cap hc0 hvec24 hcap63 hbufNe hbufBd hmsg128 hbs4_le hbs5_eq hs4 hx19_4 hx20_4
  dsimp only [MsgCStackFrame]; have hsp3 := hs3.1
  conv => arg 3; arg 2; arg 1; rw [show r3 = { r3 with x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
    cases r3; dsimp at hx19_3 hx20_3 hsp3; subst hx19_3 hx20_3 hsp3; rfl]
  rw [unpack_vec_elem block (msgPtr + 0x18#64) dq u.es]
  sym_open_inv as ⟨esCap, esPtr, hes24, hes_le, hes63, hesNe, hesBd⟩
  have hoff20 : (msgPtr + 0x18#64) + 8#64 = msgPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have hoff28 : (msgPtr + 0x18#64) + 16#64 = msgPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  rw [hoff20, hoff28]; sym_steps; sym_branch hcbz_v
  · have hesnil : u.es = [] := List.eq_nil_of_length_eq_zero
      ((bv64_ofNat_eq_zero_iff (by omega : u.es.length < 2 ^ 64)).mp (by simpa using hcbz_v))
    rw [← hoff20, ← hoff28]
    sep_rw [pack_vec_elem block (msgPtr + 0x18#64) esPtr dq esCap u.es hes24 hes_le hes63 hesNe hesBd]
    exact reaches_perm_after_1 (h_at_174 (msgCSavedRegs_step hs3) rfl rfl)
      (by rw [show bs3 = bs4 by simp [bs4, hesnil, encodeBytesField_nil]]; dsimp only [MsgCStackFrame]; sep_perm)
  · step_ct1_bytes_nonzero_prefix 4#32, 34#8, u.es, bs3, hbs3_le, hs3, esPtr, esCap, midEs, hs_mes
    sym_steps to 0x174
    sep_rw [uc_bytes_append_cap_close vecPtr bufPtr cap midEs u.es hpos_cap hvec24 hmid_fit hcap63 hbufNe hbufBd]
    rw [show midEs ++ u.es = bs4 by simp [bs4, ← hmid_def, hfield_eq, List.append_assoc], ← hoff20, ← hoff28]
    sep_rw [Entails.of_eq (vecElemTail_pos block esPtr dq esCap u.es (by omega)).symm]
    sep_rw [pack_vec_elem block (msgPtr + 0x18#64) esPtr dq esCap u.es hes24 hes_le hes63 hesNe hesBd]
    exact reaches_perm_after_2 (h_at_174 (msgCSavedRegs_step hs_mes) rfl rfl)
      (by dsimp only [MsgCStackFrame]; sep_perm)

private theorem ct1_sent_from_9c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rb r2 : MachineRegs}
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs bs2 : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 64 ≤ rb.sp.toNat) (hpos_cap : 1 ≤ cap) (hc0 : cap ≠ 0)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap63 : cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64) (hmsg128 : msgPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hbs2_le : bs2.length + (encodeBytesField 3#32 u.hdr).length ≤ cap)
    (hbs3_le : (bs2 ++ encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length ≤ cap)
    (hbs4_le : ((bs2 ++ encodeBytesField 3#32 u.hdr) ++ encodeBytesField 4#32 u.es).length +
      (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hbs5_eq : ((bs2 ++ encodeBytesField 3#32 u.hdr) ++ encodeBytesField 4#32 u.es) ++ encodeBytesField 5#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
    (hs2 : MsgCSavedRegs rb r2) (hx19_2 : r2.x19 = vecPtr) (hx20_2 : r2.x20 = msgPtr) :
    Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x9c#64)
      (ctx ∗ regsOwn r2 ∗ MsgCStackFrame rb 112 ∗ SpqrByteVecOwn block msgPtr dq u.hdr ∗
        SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗ SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
        OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗ ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs2)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 176 ∗
        (UnchunkedCt1SentPBOwn block msgPtr dq u ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u))) := by
  have hcode := ctx_code_msg_uc_ct1 hctx; have hvarint := ctx_encode_varint hctx
  have _hvd4 := hpl.no_veneers msgEncCt1SentAtom.id 0xd4
  have _hvfc := hpl.no_veneers msgEncCt1SentAtom.id 0xfc
  let bs3 := bs2 ++ encodeBytesField 3#32 u.hdr
  have h_at_108 : ∀ {r3 : MachineRegs}, MsgCSavedRegs rb r3 → r3.x19 = vecPtr → r3.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x108#64)
        (ctx ∗ regsOwn r3 ∗ MsgCStackFrame rb 112 ∗ SpqrByteVecOwn block msgPtr dq u.hdr ∗
          SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗ SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗ ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap bs3) _ :=
    fun hs3 hx19_3 hx20_3 => ct1_sent_mid_at_108 block msgPtr vecPtr bufPtr dq u cap bs bs3
      hpl hctx hsp hsp_bound hpos_cap hc0 hvec24 hcap63 hbufNe hbufBd hmsg128 hbs3_le hbs4_le hbs5_eq hs3 hx19_3 hx20_3
  dsimp only [MsgCStackFrame]; have hsp2 := hs2.1
  conv => arg 3; arg 2; arg 1; rw [show r2 = { r2 with x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
    cases r2; dsimp at hx19_2 hx20_2 hsp2; subst hx19_2 hx20_2 hsp2; rfl]
  rw [unpack_vec_elem block msgPtr dq u.hdr]
  sym_open_inv as ⟨hdCap, hdPtr, hhd24, hhd_le, hhd63, hhdNe, hhdBd⟩
  sym_steps; sym_branch hcbz_v
  · have hhdnil : u.hdr = [] := List.eq_nil_of_length_eq_zero
      ((bv64_ofNat_eq_zero_iff (by omega : u.hdr.length < 2 ^ 64)).mp (by simpa using hcbz_v))
    sep_rw [pack_vec_elem block msgPtr hdPtr dq hdCap u.hdr hhd24 hhd_le hhd63 hhdNe hhdBd]
    exact reaches_perm_after_1 (h_at_108 (msgCSavedRegs_step hs2) rfl rfl)
      (by rw [show bs2 = bs3 by simp [bs3, hhdnil, encodeBytesField_nil]]; dsimp only [MsgCStackFrame]; sep_perm)
  · step_ct1_bytes_nonzero_prefix 3#32, 26#8, u.hdr, bs2, hbs2_le, hs2, hdPtr, hdCap, midHd, hs_mhd
    sym_steps to 0x108
    sep_rw [uc_bytes_append_cap_close vecPtr bufPtr cap midHd u.hdr hpos_cap hvec24 hmid_fit hcap63 hbufNe hbufBd]
    rw [show midHd ++ u.hdr = bs3 by simp [bs3, ← hmid_def, hfield_eq, List.append_assoc]]
    sep_rw [Entails.of_eq (vecElemTail_pos block hdPtr dq hdCap u.hdr (by omega)).symm]
    sep_rw [pack_vec_elem block msgPtr hdPtr dq hdCap u.hdr hhd24 hhd_le hhd63 hhdNe hhdBd]
    exact reaches_perm_after_2 (h_at_108 (msgCSavedRegs_step hs_mhd) rfl rfl)
      (by dsimp only [MsgCStackFrame]; sep_perm)

/-- Pre-reserved `prost::encoding::message::encode<Ct1Sent, Vec<u8>>` (`msgEncCt1SentAtom`, `197i`). -/
theorem msg_enc_ct1_sent_cap_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs : List (BitVec 8))
    {encLenStack : Nat} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenCt1SentAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (V1State.Unchunked.Ct1Sent.encodedLen u) encLenStack))
    (hsn : encLenStack ≤ 112 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncCt1SentAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) cap bs 176) := by
  have hcode := ctx_code_msg_uc_ct1 hctx; have hvarint := ctx_encode_varint hctx
  have henc_len112 := AbiCallOk.mono_stackNeed hsn henc_len
  have _hv44 := hpl.no_veneers msgEncCt1SentAtom.id 0x44
  have _hv4c := hpl.no_veneers msgEncCt1SentAtom.id 0x4c
  have _hv80 := hpl.no_veneers msgEncCt1SentAtom.id 0x80
  have _hv98 := hpl.no_veneers msgEncCt1SentAtom.id 0x98
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostMsgEncodeFixedTagCapSpec]
  refine Reaches.mono_pre
    (show _ ⊢ ⌜rb.x0 = msgPtr ∧ rb.x1 = vecPtr ∧
        bs.length + (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u).length ≤ cap⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 176 ∗ UnchunkedCt1SentPBOwn block msgPtr dq u ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs) by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1, hfit⟩ => ?_)
  have hmsg_len := encodeMessage_len_eq V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u
  have hraw_len_eq : (V1State.Unchunked.Ct1Sent.encodeRaw u).length = V1State.Unchunked.Ct1Sent.encodedLen u := rfl
  rw [hraw_len_eq] at hmsg_len
  have hkey1 : encodeKey 1#32 .lengthDelimited = [10#8] := by decide
  have hkpos := encodeKey_pos 1#32 .lengthDelimited
  have hpos_cap : 1 ≤ cap := by omega
  have hc0 : cap ≠ 0 := by omega
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with x0 := msgPtr, x1 := vecPtr } by
    cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl]
  refine reaches_cap_bounds hpos_cap (by sep_frame; exact Entails.rfl)
    fun hvec24 _ hcap63 hbufNe hbufBd => ?_
  sym_stack_alloc 64; sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
  simp only [hc0, ↓reduceIte]; sym_steps; sym_branch hbeq0
  · exfalso; exact bv64_cap_ne_len (by omega : bs.length < cap) hcap63 hbeq0
  · rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbufBd]
    sym_steps; rw [bv64_ofNat_add_one (by omega : bs.length + 1 < 2 ^ 64)]
    sep_rw [store_byte_cap_close vecPtr bufPtr cap bs 10#8 hvec24 (by omega) hcap63 hbufNe hbufBd]
    have hs0 : MsgCSavedRegs rb { rb with
        x0 := msgPtr, x1 := BitVec.ofNat 64 bs.length, x8 := bufPtr,
        x9 := BitVec.zeroExtend 64 (BitVec.truncate 32 10#64), x10 := BitVec.ofNat 64 (bs.length + 1),
        x19 := vecPtr, x20 := msgPtr, x29 := rb.sp - 64#64, sp := rb.sp - 64#64,
        pstate := AtomSep.subPState (BitVec.ofNat 64 cap) (BitVec.ofNat 64 bs.length) } := ⟨rfl, {}⟩
    have hpure_len : msgPtr = msgPtr ∧ V1State.Unchunked.Ct1Sent.encodedLen u < 2 ^ 63 := ⟨rfl, by omega⟩
    sym_call henc_len112; have hs_len := msgCSavedRegs_after_call hs0 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hx0_len⟩; sym_steps
    have hcall_l := ratchet_encode_varint_cap_code_ok (onExit := onExit)
      (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) vecPtr bufPtr cap (bs ++ [10#8]) hvarint
    have hfit_l : bs.length + 1 +
        (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u))).length ≤ cap := by
      rw [hkey1] at hmsg_len; simp at hmsg_len; omega
    have hpure_l := And.intro hx0_len (And.intro (rfl : vecPtr = vecPtr) hfit_l)
    sym_call hcall_l; have hs_l := msgCSavedRegs_after_call hs_len ‹CalleeSavedPreserved _ _›
    generalize hbs0_def :
        (bs ++ [10#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) = bs0
    let bs1 := bs0 ++ encodeUint64Field 1#32 u.epoch
    let bs2 := bs1 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth
    let bs3 := bs2 ++ encodeBytesField 3#32 u.hdr
    let bs4 := bs3 ++ encodeBytesField 4#32 u.es
    let bs5 := bs4 ++ encodeBytesField 5#32 u.ct1
    have hraw_def : V1State.Unchunked.Ct1Sent.encodeRaw u =
        encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
          encodeBytesField 3#32 u.hdr ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 := rfl
    have hbs5_eq : bs5 = bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      simp [bs5, bs4, bs3, bs2, bs1, ← hbs0_def, encodeMessage, hkey1, hraw_def,
        V1State.Unchunked.Ct1Sent.encodedLen, List.append_assoc]
    have hbs5_le : bs5.length ≤ cap := by rw [hbs5_eq, List.length_append]; exact hfit
    have hbs4_le : bs4.length + (encodeBytesField 5#32 u.ct1).length ≤ cap := by
      simpa [bs5, List.length_append] using hbs5_le
    have hbs3_le : bs3.length + (encodeBytesField 4#32 u.es).length ≤ cap := by
      have : bs3.length + (encodeBytesField 4#32 u.es).length ≤ bs4.length := by simp [bs4]
      omega
    have hbs2_le : bs2.length + (encodeBytesField 3#32 u.hdr).length ≤ cap := by
      have : bs2.length + (encodeBytesField 3#32 u.hdr).length ≤ bs3.length := by simp [bs3]
      omega
    have hbs1_le : bs1.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap := by
      have : bs1.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ bs2.length := by simp [bs2]
      omega
    have hbs0_le : bs0.length + (encodeUint64Field 1#32 u.epoch).length ≤ cap := by
      have : bs0.length + (encodeUint64Field 1#32 u.epoch).length ≤ bs1.length := by simp [bs1]
      omega
    sym_open_inv [UnchunkedCt1SentPBOwn] as ⟨hmsg128⟩
    suffices h_at_84 : ∀ {r1 : MachineRegs}, MsgCSavedRegs rb r1 → r1.x19 = vecPtr → r1.x20 = msgPtr →
        Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x84#64)
          (ctx ∗ regsOwn r1 ∗ MsgCStackFrame rb 112 ∗ SpqrByteVecOwn block msgPtr dq u.hdr ∗
            SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗ SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗ ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap bs1) _ by
      sym_steps; sym_branch hcbz1
      · have hz : u.epoch = 0#64 := by simpa using hcbz1
        exact reaches_perm_from_2nd (h_at_84 (msgCSavedRegs_step hs_l) rfl rfl)
          (by rw [show bs0 = bs1 by simp [bs1, hz, encodeUint64Field_zero]]; dsimp only [MsgCStackFrame]; sep_perm)
      · have hnz : u.epoch ≠ 0#64 := by simpa using hcbz1
        have he1 : encodeUint64Field 1#32 u.epoch = [8#8] ++ encodeVarint u.epoch := by
          rw [encodeUint64Field_nonzero hnz]; rfl
        have hv_pos := encodeVarint_len_pos u.epoch
        have hbs0_lt : bs0.length < cap := by rw [he1] at hbs0_le; simp at hbs0_le; omega
        generalize hb0_gen : bs0 = b0Atom; rw [hb0_gen] at hbs0_lt hbs0_le
        sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩; simp only [hc0, ↓reduceIte]
        sym_steps; sym_branch hbeq1
        · exfalso; exact bv64_cap_ne_len hbs0_lt hcap63 hbeq1
        · rw [uninit_split_at bufPtr b0Atom.length 1 cap (by omega) hbufBd]
          sym_steps; rw [bv64_ofNat_add_one (by omega : b0Atom.length + 1 < 2 ^ 64)]
          sep_rw [store_byte_cap_close vecPtr bufPtr cap b0Atom 8#8 hvec24 (by omega) hcap63 hbufNe hbufBd]
          have hcall_u1 := ratchet_encode_varint_cap_code_ok (onExit := onExit)
            u.epoch vecPtr bufPtr cap (b0Atom ++ [8#8]) hvarint
          have hfit_u1 : b0Atom.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
            rw [he1] at hbs0_le; simp at hbs0_le; omega
          sym_call hcall_u1; have hs_u1 := msgCSavedRegs_after_call hs_l ‹CalleeSavedPreserved _ _›
          exact reaches_perm_from_2nd (h_at_84 (msgCSavedRegs_step hs_u1) rfl rfl) (by
            rw [show (b0Atom ++ [8#8]) ++ encodeVarint u.epoch = bs1 by simp [bs1, ← hb0_gen, he1, List.append_assoc]]
            dsimp only [MsgCStackFrame]; sep_perm)
    intro r1 hs1 hx19_1 hx20_1
    have h_at_9c : ∀ {r2 : MachineRegs}, MsgCSavedRegs rb r2 → r2.x19 = vecPtr → r2.x20 = msgPtr →
        Reaches onExit (pl.atomAddr msgEncCt1SentAtom.id + 0x9c#64)
          (ctx ∗ regsOwn r2 ∗ MsgCStackFrame rb 112 ∗ SpqrByteVecOwn block msgPtr dq u.hdr ∗
            SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗ SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗ ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap bs2) _ :=
      fun hs2 hx19_2 hx20_2 => ct1_sent_from_9c block msgPtr vecPtr bufPtr dq u cap bs bs2
        hpl hctx hsp (by omega) hpos_cap hc0 hvec24 hcap63 hbufNe hbufBd hmsg128 hbs2_le hbs3_le hbs4_le hbs5_eq hs2 hx19_2 hx20_2
    dsimp only [MsgCStackFrame]; have hsp1 := hs1.1
    conv => arg 3; arg 2; arg 1; rw [show r1 = { r1 with x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 64#64 } by
      cases r1; dsimp at hx19_1 hx20_1 hsp1; subst hx19_1 hx20_1 hsp1; rfl]
    cases hopt : u.auth with
    | none =>
      dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv as ⟨tail, ha48, htail40⟩; sym_steps to 0x9c
      have hnone := opt_auth_none_close block (msgPtr + 0x48#64) dq tail ha48 htail40
      rw [show (msgPtr + 0x48#64) + 8#64 = msgPtr + 0x50#64 by rw [BitVec.add_assoc]; rfl] at hnone
      sep_rw [hnone]
      exact reaches_perm_after_1 (h_at_9c (msgCSavedRegs_step hs1) rfl rfl)
        (by rw [hopt, show bs1 = bs2 by simp [bs2, hopt, encodeOptMessage]]; dsimp only [MsgCStackFrame]; sep_perm)
    | some a =>
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; sym_open_inv as ⟨ha48⟩
      rw [unpack_vec_elem block (msgPtr + 0x48#64) dq a.rootKey]
      sym_open_inv as ⟨rkCap, rkPtr, hrk24, hrk_le, hrk63, hrkNe, hrkBd⟩
      have hoff_rk8 : (msgPtr + 0x48#64) + 8#64 = msgPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
      have hoff_rk16 : (msgPtr + 0x48#64) + 16#64 = msgPtr + 0x58#64 := by rw [BitVec.add_assoc]; rfl
      rw [hoff_rk8, hoff_rk16]; sym_steps; sym_branch hcmn
      · exfalso
        have hnat := congrArg BitVec.toNat (by simpa using hcmn : BitVec.ofNat 64 rkCap + 1#64 = 0#64)
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; omega
      · sym_steps; rw [← hoff_rk8, ← hoff_rk16]
        sep_rw [pack_vec_elem block (msgPtr + 0x48#64) rkPtr dq rkCap a.rootKey hrk24 hrk_le hrk63 hrkNe hrkBd]
        sep_rw [opt_auth_some_pack block (msgPtr + 0x48#64) dq a ha48]
        have hcall_a := msg_enc_authenticator_cap_atom_ok (onExit := onExit)
          block (msgPtr + 0x48#64) vecPtr bufPtr dq a cap bs1 hpl hctx
        have hpure_a : msgPtr + 0x48#64 = msgPtr + 0x48#64 ∧ vecPtr = vecPtr ∧
            bs1.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length ≤ cap :=
          ⟨rfl, rfl, by simpa [hopt, encodeOptMessage] using hbs1_le⟩
        sym_call hcall_a; have hs_a := msgCSavedRegs_after_call hs1 ‹CalleeSavedPreserved _ _›
        exact reaches_perm_from_2nd (h_at_9c (msgCSavedRegs_step hs_a) rfl rfl) (by
          rw [hopt, show bs1 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a = bs2 by simp [bs2, hopt, encodeOptMessage]]
          dsimp only [MsgCStackFrame, OptProtoAuthenticatorOwn]; sep_perm)

end LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode
