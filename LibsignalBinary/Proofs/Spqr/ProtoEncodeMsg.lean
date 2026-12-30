/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgB
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgC

/-!
# SPQR v1.6.0 Unified `prost::encoding::message::encode` Contracts (`ProtoEncodeMsg`)

Assembles all 7 `prost::encoding::message::encode` pre-reserved `AbiCallOk` contracts in
`SpqrAtoms` (`ChainParams`, `Authenticator`, `EpochDirection`, `PolynomialDecoder`,
`PolynomialEncoder`, `unchunked::EkSentCt1Received`, and `unchunked::Ct1Sent`) under
`ProtoEncodePlacement` + `ProtoEncodeCodeCtx` + `memcpyAtom` for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails Reaches sepConj_mono_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB ProtoAuthenticator EpochDirectionPB
  PolynomialDecoder PolynomialEncoder V1State
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeMessage)
open LibsignalBinary.Proofs.Spqr.Defs (ProtoAuthenticatorOwn EpochDirectionPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  PolynomialDecoderPBOwn PolynomialEncoderPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn UnchunkedCt1SentPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  msgEncChainParamsAtom msgEncAuthenticatorAtom msgEncEpochDirectionAtom
  msgEncPolyDecoderAtom msgEncPolyEncoderAtom
  msgEncUcEkSentCt1RecvAtom msgEncUcCt1SentAtom
  ProtoEncodePlacement ProtoEncodedLenCodeCtx ProtoEncodeCodeCtx
  prostMsgEncodeChainParamsCapSpec prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (
  enc_len_poly_encoder_ok enc_len_poly_decoder_ok
  enc_len_uc_ek_sent_ct1_recv_ok enc_len_uc_ct1_sent_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA (
  prost_msg_encode_chain_params_cap_atom_ok
  prost_msg_encode_authenticator_cap_atom_ok
  prost_msg_encode_epoch_direction_cap_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (
  prost_msg_encode_poly_decoder_cap_with_len_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgB (
  prost_msg_encode_poly_encoder_cap_with_len_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase (
  prost_msg_encode_uc_ek_sent_ct1_recv_cap_with_deps_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgC (
  prost_msg_encode_uc_ct1_sent_cap_with_deps_ok
)

/-! ## 1. Shared Context & `memcpy` Bridge Helpers -/

theorem ctx_encoded_len_of_encode {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ ProtoEncodedLenCodeCtx pl :=
  Entails.trans hctx (by unfold ProtoEncodeCodeCtx; sep_cancel)

theorem memcpy_uninit_in_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) := by
  intro rb frame hsp hframe
  exact Reaches.mono_pre (sepConj_mono_left _ hmemcpy)
    (memcpy_uninit_sym_ok dq srcBs hsym_memcpy rb frame hsp hframe)

/-! ## 2. All 7 `prost::encoding::message::encode` Pre-Reserved `AbiCallOk` Contracts -/

/-- `prost::encoding::message::encode<ChainParams, Vec<u8>>` (`msgEncChainParamsAtom`). -/
theorem prost_msg_encode_chain_params_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tag : BitVec 32) (p : ChainParamsPB) (vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr msgEncChainParamsAtom.id) ctx
      (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs) :=
  prost_msg_encode_chain_params_cap_atom_ok tag p vecPtr bufPtr cap bs hpl hctx

/-- `prost::encoding::message::encode<Authenticator, Vec<u8>>` (`msgEncAuthenticatorAtom`, tag `2`). -/
theorem prost_msg_encode_authenticator_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (a : ProtoAuthenticator) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (ProtoAuthenticatorOwn block msgPtr dq a)
        (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap bs 112) :=
  prost_msg_encode_authenticator_cap_atom_ok block msgPtr vecPtr bufPtr dq a cap bs
    hpl hsym_memcpy hctx hmemcpy

/-- `prost::encoding::message::encode<EpochDirection, Vec<u8>>` (`msgEncEpochDirectionAtom`). -/
theorem prost_msg_encode_epoch_direction_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (ed : EpochDirectionPB) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncEpochDirectionAtom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (EpochDirectionPBOwn block msgPtr dq ed)
        (encodeMessage EpochDirectionPB.encodeRaw tag ed) cap bs 112) :=
  prost_msg_encode_epoch_direction_cap_atom_ok block tag msgPtr vecPtr bufPtr dq ed cap bs
    hpl hsym_memcpy hctx hmemcpy

/-- `prost::encoding::message::encode<PolynomialDecoder, Vec<u8>>` (`msgEncPolyDecoderAtom`). -/
theorem prost_msg_encode_poly_decoder_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (pb : PolynomialDecoder) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncPolyDecoderAtom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (PolynomialDecoderPBOwn block msgPtr dq pb)
        (encodeMessage PolynomialDecoder.encodeRaw tag pb) cap bs 176) :=
  prost_msg_encode_poly_decoder_cap_with_len_ok block tag msgPtr vecPtr bufPtr dq pb cap bs
    hpl hctx
    (enc_len_poly_decoder_ok block msgPtr dq pb (ctx_encoded_len_of_encode hctx))
    (fun srcBs => memcpy_uninit_in_ctx dq srcBs hsym_memcpy hmemcpy)

/-- `prost::encoding::message::encode<PolynomialEncoder, Vec<u8>>` (`msgEncPolyEncoderAtom`, tag `2`). -/
theorem prost_msg_encode_poly_encoder_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (pb : PolynomialEncoder) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncPolyEncoderAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (PolynomialEncoderPBOwn block msgPtr dq pb)
        (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) cap bs 176) :=
  prost_msg_encode_poly_encoder_cap_with_len_ok block msgPtr vecPtr bufPtr dq pb cap bs
    hpl hctx
    (enc_len_poly_encoder_ok block msgPtr dq pb (ctx_encoded_len_of_encode hctx))
    (fun srcBs => memcpy_uninit_in_ctx dq srcBs hsym_memcpy hmemcpy)

/-- `prost::encoding::message::encode<unchunked::EkSentCt1Received, Vec<u8>>` (`msgEncUcEkSentCt1RecvAtom`, tag `1`). -/
theorem prost_msg_encode_uc_ek_sent_ct1_recv_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncUcEkSentCt1RecvAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) cap bs 176) :=
  prost_msg_encode_uc_ek_sent_ct1_recv_cap_with_deps_ok block msgPtr vecPtr bufPtr dq u cap bs
    hpl hctx
    (enc_len_uc_ek_sent_ct1_recv_ok block msgPtr dq u (ctx_encoded_len_of_encode hctx))
    (fun a curBs => prost_msg_encode_authenticator_ok block (msgPtr + 0x30#64) vecPtr bufPtr
      dq a cap curBs hpl hsym_memcpy hctx hmemcpy)
    (fun srcBs => memcpy_uninit_in_ctx dq srcBs hsym_memcpy hmemcpy)

/-- `prost::encoding::message::encode<unchunked::Ct1Sent, Vec<u8>>` (`msgEncUcCt1SentAtom`, tag `1`). -/
theorem prost_msg_encode_uc_ct1_sent_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncUcCt1SentAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) cap bs 176) :=
  prost_msg_encode_uc_ct1_sent_cap_with_deps_ok block msgPtr vecPtr bufPtr dq u cap bs
    hpl hctx
    (enc_len_uc_ct1_sent_ok block msgPtr dq u (ctx_encoded_len_of_encode hctx))
    (fun a curBs => prost_msg_encode_authenticator_ok block (msgPtr + 0x48#64) vecPtr bufPtr
      dq a cap curBs hpl hsym_memcpy hctx hmemcpy)
    (fun srcBs => memcpy_uninit_in_ctx dq srcBs hsym_memcpy hmemcpy)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg
