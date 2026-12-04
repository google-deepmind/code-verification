/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenMid -- proof-setup: allow-public-import

/-!
# Top-Level `V1State::encoded_len` & Umbrella Exports (`Cli.SpqrSendEncodedLenTop`)

Exports the `0-sorry` `AbiCallOk` contract (`prostEncodedLenSpec`, `stackNeed = 80`) for
`<V1State as prost::Message>::encoded_len` (`encLenV1StateAtom` + jump table `encLenV1StateJtAtom`)
and re-exports all 16 SPQR `encoded_len` contracts and pure `Proto` bridge theorems
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenTop

open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx
  encLenV1StateAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (V1StatePBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (prostEncodedLenSpec)

export LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (
  prostEncodedLenSpec prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
  pqRatchetStateEncodedLen pqRatchetStateEncodedLen_eq_encodeState_length
)
export LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (
  v1StateEncodedLen v1StateEncodedLen_eq_proto v1State_encodedLen_eq_encode_length
  chainPB_encodedLen_eq_encode_length pqRatchetState_subbounds_of_lt
)
export LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (
  optVersionNegotiationPBFieldEncodedLen optVersionNegotiationPBFieldEncodedLen_eq_proto
  optChainPBFieldEncodedLen optChainPBFieldEncodedLen_eq_proto
  optPqRatchetInnerFieldEncodedLen
)
export LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf (
  enc_len_poly_encoder_ok enc_len_proto_poly_encoder_ok
  enc_len_poly_decoder_ok enc_len_proto_poly_decoder_ok
  enc_len_uc_keys_unsampled_ok
)
export LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf (
  enc_len_uc_no_header_recv_ok enc_len_uc_ct2_sent_ok
  enc_len_uc_ek_sent_ok enc_len_uc_header_recv_ok enc_len_uc_header_sent_ok
)
export LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf (
  enc_len_uc_ek_sent_ct1_recv_ok enc_len_uc_ct1_sent_ok enc_len_uc_ct1_sent_ek_recv_ok
)
export LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenMid (
  enc_len_epoch_ok enc_len_chain_ok enc_len_ch_header_sent_ok enc_len_ch_ct1_sampled_ok
)

theorem enc_len_v1_state_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (pb : V1State) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenV1StateAtom.id) ctx
      (prostEncodedLenSpec selfPtr (V1StatePBOwn block selfPtr dq pb)
        (V1State.encodedLen pb) 80) :=
  LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf.enc_len_v1_state_ok block selfPtr dq pb hpl hctx

end LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenTop
