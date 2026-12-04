/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf

/-! # Mid-Tier Composite SPQR `prost::Message::encoded_len` Proofs (`Cli.SpqrSendEncodedLenMid`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenMid

open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ChainEpochPB ChainPB V1State)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx
  encLenChainEpochAtom encLenChainAtom encLenChunkedHeaderSentAtom encLenChunkedCt1SampledAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (ChainEpochPBOwn ChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (ChunkedHeaderSentPBOwn ChunkedCt1SampledPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (prostEncodedLenSpec)

theorem enc_len_epoch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (ep : ChainEpochPB) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChainEpochAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChainEpochPBOwn block selfPtr dq ep)
        (ChainEpochPB.encodedLen ep) 16) :=
  LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf.enc_len_epoch_ok block selfPtr dq ep hctx

theorem enc_len_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (ch : ChainPB) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChainAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChainPBOwn block selfPtr dq ch)
        (ChainPB.encodedLen ch) 96) :=
  LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf.enc_len_chain_ok block selfPtr dq ch hpl hctx

theorem enc_len_ch_header_sent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.HeaderSent)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChunkedHeaderSentAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChunkedHeaderSentPBOwn block selfPtr dq v)
        (V1State.Chunked.HeaderSent.encodedLen v) 48) :=
  LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf.enc_len_ch_header_sent_ok block selfPtr dq v hpl hctx

theorem enc_len_ch_ct1_sampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.Ct1Sampled)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChunkedCt1SampledAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChunkedCt1SampledPBOwn block selfPtr dq v)
        (V1State.Chunked.Ct1Sampled.encodedLen v) 48) :=
  LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf.enc_len_ch_ct1_sampled_ok block selfPtr dq v hpl hctx

end LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenMid
