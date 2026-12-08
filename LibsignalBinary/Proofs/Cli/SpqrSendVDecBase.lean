/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import ProofLib.VDec -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TightSize -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVarint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import GeneratedLean.VDec.CliSpqrSendDecomp -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendDropPb
import LibsignalBinary.Proofs.Cli.SpqrSendDropStates
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePoly
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf

/-!
# VDec Base Environment & Shared Exit Blocks for `spqr::send::<Coins>` (`Cli.SpqrSendVDecBase`)

Defines the unified 76-entry `CalleeEnv` (`cliSpqrSendCallees`), proves `CalleeAbiEnv` once
(`cliSpqrSendCallees_ok`), and proves shared exit / epilogue IR blocks (`B99..B102`, `B14`)
for `GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendIR`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono pers_dup
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface CALLOC_ALLZEROP_ZERO_MAX)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error EncodingError MlKem Epoch Chunk PolyEncoder PolyDecoder Authenticator
  ChainEpoch Chain EpochSecret States Message spqrPolyApi spqrAuthApi
  VersionNegotiationPB ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB
  ProtoAuthenticator ProtoPolynomialEncoder ProtoPolynomialDecoder
  PolynomialEncoder PolynomialDecoder V1State PqRatchetState
  protoPolyEncoderToPb protoPolyDecoderToPb
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeMessage)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice (mlkemPk1Spec mlkemPk2Spec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open CryptoVerification.SpqrV1Sync.SendTotal (EncWF BOkTight)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx coinsFillUninitSpec coinsFillSpec coins_fill_uninit_sym_ok coins_fill_sym_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  CliSpqrSendPlacement CliSpqrSendLoadedCtx spqrSendCoinsAtom
  roDataAtomLoaded_ptsTo_bounds
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn ProtoAuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn
  EpochDirectionPBOwn ChainEpochPBOwn ChainPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  StatesOwn PolynomialEncoderPBOwn PolynomialDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn UnchunkedHeaderSentPBOwn UnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn UnchunkedNoHeaderReceivedPBOwn UnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn UnchunkedCt2SentPBOwn
  ChunkedHeaderSentPBOwn ChunkedCt1SampledPBOwn V1StatePBOwn
  OptPolyEncoderPBOwn OptUnchunkedCt1SentPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  spqrDecodeStateSpec statesFromPbSpec statesIntoPbSpec
  polyEncoderNextChunkPtrSpec sendChunkSingleSpec sendChunkBraidSpec
  authUpdateCallSpec authMacHdrCallSpec polyEncoderEncodeBytesCallSpec hkdfToVecCallSpec
  chainFromPbSpec chainIntoPbSpec chainFromVnCallSpec chainAddEpochCallSpec
  chainSendKeyCallSpec messageSerializeCallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets CliSpqrSendExtDeps SignalMessageBuilder MkgGenerator NextChunkExtraPre NextChunkExtraPost
  mlkemFromSeedCallSpec mlkemEncaps1CallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  polyEncoderEncodeBytesTag64CallSpec polyEncoderNextChunkTag64PtrSpec sendChunkBraidTag64Spec
)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk deallocOk_of_runtime freeBlockNoRefundSpec dealloc_no_refund_ok
  dropGlueFixedSpec dropSliceChainEpochFixedSpec dropSliceChainEpochEmptySpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (
  drop_slice_chain_epoch_fixed_ok drop_slice_chain_epoch_empty_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropPb (
  drop_opt_pb_ct1_sent_fixed_ok drop_pb_chain_fixed_ok drop_opt_pb_poly_encoder_fixed_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropStates (drop_states_fixed_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec ratchet_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (
  prostEncodedLenSpec prostMsgEncodeChainParamsCapSpec
  prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec
  msg_enc_chain_params_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (
  msg_enc_authenticator_cap_atom_ok msg_enc_epoch_direction_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePoly (
  msg_enc_poly_encoder_cap_atom_ok msg_enc_proto_poly_encoder_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec (
  msg_enc_poly_decoder_cap_atom_ok msg_enc_proto_poly_decoder_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc (
  msg_enc_ek_sent_ct1_received_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode (msg_enc_ct1_sent_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendRawVec (
  ratchetRawVecSubStackNeed ratchetDoReserveSpec ratchet_do_reserve_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (
  polyEncoder_encodedLen_eq polyDecoder_encodedLen_eq
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf (
  enc_len_poly_encoder_ok enc_len_proto_poly_encoder_ok
  enc_len_poly_decoder_ok enc_len_proto_poly_decoder_ok
  enc_len_uc_keys_unsampled_ok enc_len_uc_no_header_recv_ok enc_len_uc_ct2_sent_ok
  enc_len_uc_ek_sent_ok enc_len_uc_header_recv_ok enc_len_uc_header_sent_ok
  enc_len_uc_ek_sent_ct1_recv_ok enc_len_uc_ct1_sent_ok enc_len_uc_ct1_sent_ek_recv_ok
  enc_len_epoch_ok enc_len_chain_ok enc_len_ch_header_sent_ok enc_len_ch_ct1_sampled_ok
  enc_len_v1_state_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (
  chainSendKeyPanicSpec CliSpqrSendPanicExtDeps
)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (keysUnsampledArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (sendChainCalleeStack)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendMachCFG cliSpqrSendIR)
open VDec.IR (AllocaId CalleeEnv IRReaches Val wpOps)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret calleeEntryOk_data abiCallSpec abiCallSpecSret
)

/-! ## 1. Unified `CalleeEnv` for `cliSpqrSendMachCFG` (All 76 `symSigs`) -/

@[expose, reducible] def cliSpqrSendCalleeList {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (p8 p9 p10 p25 : VDec.IR.IRCallSpec → Prop) : List (VDec.IR.IRCallSpec → Prop) := [
    -- [0] __rust_alloc (2, 1)
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    -- [1] __rust_dealloc (3, 0)
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    -- [2] __rust_alloc_zeroed (2, 1)
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa (Nat.max 48 callocStack)),
    -- [3] __rust_no_alloc_shim_is_unstable_v2 (0, 0)
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    -- [4] spqr::decode_state (1, 0, sret)
    fun s => ∃ vecHdrPtr sretPtr dq bs pa sa, bs.length ≤ 300000 ∧ TopStateTight F K bs ∧
      s = abiCallSpecSret 1 0 (spqrDecodeStateSpec m.Heap m.Block vecHdrPtr sretPtr dq bs pa sa
        (B.decodeStatePhys bs.length) (B.decodeStateSlots bs.length) B.decodeStateStack),
    -- [5] spqr::chain_from_version_negotiation (1, 0, sret)
    fun s => ∃ vnPtr sretPtr dqVn vn pa sa,
      s = abiCallSpecSret 1 0 (chainFromVnCallSpec F m.Heap m.Block vnPtr sretPtr dqVn vn pa sa
        B.chainFromVnPhys B.chainFromVnSlots B.chainFromVnStack),
    -- [6] States::from_pb (1, 0, sret)
    fun s => ∃ pbPtr sretPtr pb pa sa, (∃ st0, BOkTight (F := F) st0 ∧ pb = st0.into_pb) ∧
      s = abiCallSpecSret 1 0 (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb pa sa
        B.statesFromPbPhys B.statesFromPbSlots B.statesFromPbStack),
    -- [7] States::into_pb (1, 0, sret)
    fun s => ∃ selfPtr sretPtr, ∃ st : States spqrPolyApi (spqrAuthApi F), ∃ pa sa, BOkTight (F := F) st ∧
      s = abiCallSpecSret 1 0 (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st pa sa
        B.statesIntoPbPhys B.statesIntoPbSlots B.statesIntoPbStack),
    -- [8] KeyPairCompressedBytes::pk1 (1, 1)
    p8,
    -- [9] KeyPairCompressedBytes::pk2 (1, 1)
    p9,
    -- [10] KeyPairCompressedBytes::from_seed (1, 0, sret)
    p10,
    -- [11] Ct1Sampled::send_ct1_chunk (1, 0, sret)
    fun s => ∃ UcOwn selfPtr sretPtr enc enc' dec chunk pa sa,
      Relocatable 0x80 UcOwn ∧ (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
      s = abiCallSpecSret 1 0 (sendChunkBraidTag64Spec m.Block 0x80 64 UcOwn selfPtr sretPtr enc enc' dec chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack),
    -- [12] HeaderSent::send_ek_chunk (1, 0, sret)
    fun s => ∃ UcOwn selfPtr sretPtr enc enc' dec chunk pa sa,
      Relocatable 0x50 UcOwn ∧ (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
      s = abiCallSpecSret 1 0 (sendChunkBraidSpec m.Block 0x50 64 UcOwn selfPtr sretPtr enc enc' dec chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack),
    -- [13] Authenticator::update (4, 0)
    fun s => ∃ selfPtr kPtr dqK auth ep k pa sa, auth.rootKey.length = 32 ∧ k.length = 32 ∧
      s = abiCallSpec 4 0 (authUpdateCallSpec F m.Heap m.Block selfPtr kPtr dqK auth ep k pa sa
        B.authUpdatePhys B.authUpdateSlots B.authUpdateStack),
    -- [14] Authenticator::mac_hdr (4, 0, sret)
    fun s => ∃ selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac pa sa, hdr.length = 64 ∧
      s = abiCallSpecSret 4 0 (authMacHdrCallSpec F m.Heap m.Block selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac pa sa
        B.authMacHdrPhys B.authMacHdrSlots B.authMacHdrStack),
    -- [15] EkReceivedCt1Sampled::send_ct1_chunk (1, 0, sret)
    fun s => ∃ TailOwn selfPtr sretPtr enc enc' chunk pa sa,
      Relocatable 0x80 TailOwn ∧ (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
      s = abiCallSpecSret 1 0 (sendChunkSingleSpec m.Block 0x80 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack),
    -- [16] Ct1Received::send_ek_chunk (1, 0, sret)
    fun s => ∃ TailOwn selfPtr sretPtr enc enc' chunk pa sa,
      Relocatable 0x68 TailOwn ∧ (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
      s = abiCallSpecSret 1 0 (sendChunkSingleSpec m.Block 0x68 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack),
    -- [17] Message::serialize (2, 0, sret)
    fun s => ∃ msgPtr sretPtr dqMsg msg idx pa sa,
      s = abiCallSpecSret 2 0 (messageSerializeCallSpec m.Heap m.Block msgPtr sretPtr dqMsg msg idx pa sa
        B.msgSerializePhys B.msgSerializeSlots B.msgSerializeStack),
    -- [18] Ct2Sampled::send_ct2_chunk (1, 0, sret)
    fun s => ∃ TailOwn selfPtr sretPtr enc enc' chunk pa sa,
      Relocatable 0x38 TailOwn ∧ (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
      s = abiCallSpecSret 1 0 (sendChunkSingleSpec m.Block 0x38 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack),
    -- [19] Chain::from_pb (1, 0, sret)
    fun s => ∃ pbPtr sretPtr pb pa sa,
      s = abiCallSpecSret 1 0 (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa m.freeStackNeed),
    -- [20] Chain::into_pb (1, 0, sret)
    fun s => ∃ selfPtr sretPtr ch pa sa,
      s = abiCallSpecSret 1 0 (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch pa sa m.mallocStackNeed m.freeStackNeed),
    -- [21] Chain::send_key (2, 0, sret) — supports both ok and panic specs
    fun s =>
      (∃ selfPtr sretPtr ch ch' ep res pa sa,
        s = abiCallSpecSret 2 0 (chainSendKeyCallSpec F m.Heap m.Block selfPtr sretPtr ch ch' ep res pa sa
          B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack)) ∨
      (∃ selfPtr sretPtr ch ep pa sa,
        s = abiCallSpecSret 2 0 (chainSendKeyPanicSpec F m.Heap m.Block selfPtr sretPtr ch ep .ctrOverflow abortPre pa sa
          B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack)),
    -- [22] Chain::add_epoch (2, 0)
    fun s => ∃ selfPtr esPtr ch ch' es pa sa,
      s = abiCallSpec 2 0 (chainAddEpochCallSpec F m.Heap m.Block selfPtr esPtr ch ch' es pa sa
        (B.chainAddEpochPhys ch.links.length) (B.chainAddEpochSlots ch.links.length) B.chainAddEpochStack),
    -- [23] KeysSampled::send_hdr_chunk (1, 0, sret)
    fun s => ∃ TailOwn selfPtr sretPtr enc enc' chunk pa sa,
      Relocatable 0x68 TailOwn ∧ (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
      s = abiCallSpecSret 1 0 (sendChunkSingleSpec m.Block 0x68 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack),
    -- [24] hkdf_to_vec (7, 0, sret)
    fun s => ∃ saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo salt ikm info okmLen pa sa,
      okmLen ≤ 64 ∧
      s = abiCallSpecSret 7 0 (hkdfToVecCallSpec F m.Heap m.Block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen pa sa B.hkdfToVecPhys B.hkdfToVecSlots B.hkdfToVecStack),
    -- [25] mlkem::encapsulate1 (7, 0, sret)
    p25,
    -- [26] GlobalLogger::log (dead: MAX_LOG_LEVEL_FILTER = 0)
    fun _ => False,
    -- [27] PolyEncoder::next_chunk (1, 0, sret)
    fun s =>
      (∃ encPtr chunkPtr enc enc' chunk pa sa,
        (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
        s = abiCallSpecSret 1 0 (polyEncoderNextChunkPtrSpec m.Block encPtr chunkPtr enc enc' chunk
          (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)) ∨
      (∃ encPtr chunkPtr enc enc' chunk pa sa,
        (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
        s = abiCallSpecSret 1 0 (polyEncoderNextChunkTag64PtrSpec m.Block encPtr chunkPtr enc enc' chunk
          (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)),
    -- [28] PolyEncoder::encode_bytes (2, 0, sret)
    fun s =>
      (∃ sretPtr msgPtr dqMsg msg res pa sa,
        s = abiCallSpecSret 2 0 (polyEncoderEncodeBytesCallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
          (B.encodeBytesPhys msg.length) (B.encodeBytesSlots msg.length) B.encodeBytesStack)) ∨
      (∃ sretPtr msgPtr dqMsg msg res pa sa,
        s = abiCallSpecSret 2 0 (polyEncoderEncodeBytesTag64CallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
          (B.encodeBytesPhys msg.length) (B.encodeBytesSlots msg.length) B.encodeBytesStack)),
    -- [29] memcpy (3, 1)
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    -- [30] signal_session_coins_fill (2, 1)
    fun s =>
      (∃ dqTape dstPtr nextPtr len tape, s = abiCallSpec 2 1 (coinsFillUninitSpec pl dqTape dstPtr nextPtr len tape)) ∨
      (∃ dqTape dstPtr nextPtr oldDst tape, s = abiCallSpec 2 1 (coinsFillSpec pl dqTape dstPtr nextPtr oldDst tape)),
    -- [31] dropOptPbPolyEncoderAtom (1, 0)
    fun s => ∃ ptr opt pa sa,
      s = abiCallSpec 1 0 (dropGlueFixedSpec m.Heap ptr 0x38 (OptPolyEncoderPBOwn m.Block ptr .full opt) pa sa (64 + m.freeStackNeed)),
    -- [32] dropOptPbCt1SentAtom (1, 0)
    fun s => ∃ ptr opt pa sa,
      s = abiCallSpec 1 0 (dropGlueFixedSpec m.Heap ptr 0x80 (OptUnchunkedCt1SentPBOwn m.Block ptr .full opt) pa sa (32 + m.freeStackNeed)),
    -- [33] dropPbChainAtom (1, 0)
    fun s => ∃ ptr pb pa sa,
      s = abiCallSpec 1 0 (dropGlueFixedSpec m.Heap ptr 0x50 (ChainPBOwn m.Block ptr .full pb) pa sa (48 + m.freeStackNeed)),
    -- [34] dropStatesAtom (1, 0)
    fun s => ∃ ptr, ∃ st : States spqrPolyApi (spqrAuthApi F), ∃ pa sa,
      s = abiCallSpec 1 0 (dropGlueFixedSpec m.Heap ptr 0x3a0 (StatesOwn m.Block ptr .full st) pa sa (64 + m.freeStackNeed)),
    -- [35] dropSliceChainEpochAtom (2, 0)
    fun s =>
      (∃ basePtr es pa sa, s = abiCallSpec 2 0 (dropSliceChainEpochFixedSpec m.Heap m.Block basePtr es pa sa (32 + m.freeStackNeed))) ∨
      (∃ basePtr pa sa, s = abiCallSpec 2 0 (dropSliceChainEpochEmptySpec m.Heap basePtr pa sa (32 + m.freeStackNeed))),
    -- [36] ratchetEncodeVarintAtom (2, 1)
    fun s => ∃ val vecPtr bufPtr cap bs, s = abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs),
    -- [37] msgEncChainParamsAtom (4, 1)
    fun s => ∃ tag p vecPtr bufPtr cap bs, s = abiCallSpec 4 1 (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs),
    -- [38] msgEncAuthenticatorAtom (2, 1)
    fun s => ∃ msgPtr vecPtr bufPtr dq a cap bs,
      s = abiCallSpec 2 1 (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (ProtoAuthenticatorOwn m.Block msgPtr dq a) (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap bs 112),
    -- [39] msgEncPolyDecoderAtom (3, 1)
    fun s =>
      (∃ tag msgPtr vecPtr bufPtr dq, ∃ pb : PolynomialDecoder, ∃ cap bs,
        s = abiCallSpec 3 1 (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
          (PolynomialDecoderPBOwn m.Block msgPtr dq pb) (encodeMessage PolynomialDecoder.encodeRaw tag pb) cap bs 176)) ∨
      (∃ tag msgPtr vecPtr bufPtr dq, ∃ pb : ProtoPolynomialDecoder, ∃ cap bs,
        s = abiCallSpec 3 1 (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
          (ProtoPolyDecoderOwn m.Block msgPtr dq pb) (encodeMessage PolynomialDecoder.encodeRaw tag (protoPolyDecoderToPb pb)) cap bs 176)),
    -- [40] msgEncPolyEncoderAtom (2, 1)
    fun s =>
      (∃ msgPtr vecPtr bufPtr dq, ∃ pb : PolynomialEncoder, ∃ cap bs,
        s = abiCallSpec 2 1 (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
          (PolynomialEncoderPBOwn m.Block msgPtr dq pb) (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) cap bs 176)) ∨
      (∃ msgPtr vecPtr bufPtr dq, ∃ pb : ProtoPolynomialEncoder, ∃ cap bs,
        s = abiCallSpec 2 1 (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
          (ProtoPolyEncoderOwn m.Block msgPtr dq pb) (encodeMessage PolynomialEncoder.encodeRaw 2#32 (protoPolyEncoderToPb pb)) cap bs 176)),
    -- [41] msgEncEpochDirectionAtom (3, 1)
    fun s => ∃ tag msgPtr vecPtr bufPtr dq ed cap bs,
      s = abiCallSpec 3 1 (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (EpochDirectionPBOwn m.Block msgPtr dq ed) (encodeMessage EpochDirectionPB.encodeRaw tag ed) cap bs 112),
    -- [42] msgEncEkSentCt1ReceivedAtom (2, 1)
    fun s => ∃ msgPtr vecPtr bufPtr dq u cap bs,
      s = abiCallSpec 2 1 (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedEkSentCt1ReceivedPBOwn m.Block msgPtr dq u) (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) cap bs 176),
    -- [43] msgEncCt1SentAtom (2, 1)
    fun s => ∃ msgPtr vecPtr bufPtr dq u cap bs,
      s = abiCallSpec 2 1 (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedCt1SentPBOwn m.Block msgPtr dq u) (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) cap bs 176),
    -- [44] ratchetDoReserveAtom (3, 1)
    fun s => ∃ selfPtr oldCap bs pa sa,
      s = abiCallSpec 3 1 (ratchetDoReserveSpec m.Heap m.Block selfPtr oldCap bs pa sa (ratchetRawVecSubStackNeed m)),
    -- [45] encLenCt1SentEkReceivedAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (UnchunkedCt1SentEkReceivedPBOwn m.Block selfPtr dq v) (V1State.Unchunked.Ct1SentEkReceived.encodedLen v) 16),
    -- [46] encLenCt2SentAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (UnchunkedCt2SentPBOwn m.Block selfPtr dq v) (V1State.Unchunked.Ct2Sent.encodedLen v) 16),
    -- [47] encLenChainEpochAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (ChainEpochPBOwn m.Block selfPtr dq v) (ChainEpochPB.encodedLen v) 16),
    -- [48] encLenKeysUnsampledAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (UnchunkedKeysUnsampledPBOwn m.Block selfPtr dq v) (V1State.Unchunked.KeysUnsampled.encodedLen v) 16),
    -- [49] encLenPolyEncoderAtom (1, 1)
    fun s =>
      (∃ selfPtr dq, ∃ v : PolynomialEncoder, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (PolynomialEncoderPBOwn m.Block selfPtr dq v) (PolynomialEncoder.encodedLen v) 16)) ∨
      (∃ selfPtr dq, ∃ v : ProtoPolynomialEncoder, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (ProtoPolyEncoderOwn m.Block selfPtr dq v) (PolynomialEncoder.encodedLen (protoPolyEncoderToPb v)) 16)),
    -- [50] encLenHeaderReceivedAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (UnchunkedHeaderReceivedPBOwn m.Block selfPtr dq v) (V1State.Unchunked.HeaderReceived.encodedLen v) 16),
    -- [51] encLenV1StateAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (V1StatePBOwn m.Block selfPtr dq v) (V1State.encodedLen v) 80),
    -- [52] encLenChainAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (ChainPBOwn m.Block selfPtr dq v) (ChainPB.encodedLen v) 96),
    -- [53] encLenChunkedCt1SampledAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (ChunkedCt1SampledPBOwn m.Block selfPtr dq v) (V1State.Chunked.Ct1Sampled.encodedLen v) 48),
    -- [54] encLenCt1SentAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (UnchunkedCt1SentPBOwn m.Block selfPtr dq v) (V1State.Unchunked.Ct1Sent.encodedLen v) 16),
    -- [55] encLenHeaderSentAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (UnchunkedHeaderSentPBOwn m.Block selfPtr dq v) (V1State.Unchunked.HeaderSent.encodedLen v) 16),
    -- [56] encLenPolyDecoderAtom (1, 1)
    fun s =>
      (∃ selfPtr dq, ∃ v : PolynomialDecoder, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (PolynomialDecoderPBOwn m.Block selfPtr dq v) (PolynomialDecoder.encodedLen v) 16)) ∨
      (∃ selfPtr dq, ∃ v : ProtoPolynomialDecoder, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (ProtoPolyDecoderOwn m.Block selfPtr dq v) (PolynomialDecoder.encodedLen (protoPolyDecoderToPb v)) 16)),
    -- [57] encLenChunkedHeaderSentAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (ChunkedHeaderSentPBOwn m.Block selfPtr dq v) (V1State.Chunked.HeaderSent.encodedLen v) 48),
    -- [58] encLenEkSentAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (UnchunkedEkSentPBOwn m.Block selfPtr dq v) (V1State.Unchunked.EkSent.encodedLen v) 16),
    -- [59] encLenEkSentCt1ReceivedAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (UnchunkedEkSentCt1ReceivedPBOwn m.Block selfPtr dq v) (V1State.Unchunked.EkSentCt1Received.encodedLen v) 16),
    -- [60] encLenNoHeaderReceivedAtom (1, 1)
    fun s => ∃ selfPtr dq v, s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (UnchunkedNoHeaderReceivedPBOwn m.Block selfPtr dq v) (V1State.Unchunked.NoHeaderReceived.encodedLen v) 16),
    -- [61..75] .rodata & data symbols
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

/-- Non-ML-KEM `CalleeEnv` (`[8]`, `[9]`, `[10]`, `[25]` disabled), used by all 9 non-ML-KEM
arms, `b50_chain_*`, drop, and state-encode VDec shards. -/
@[expose] def cliSpqrSendCallees {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) : CalleeEnv :=
  calleeEnvOfList pl cliSpqrSendMachCFG.symSigs
    (cliSpqrSendCalleeList pl m F K B abortPre callocStack
      (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))

/-- Full ML-KEM-enabled `CalleeEnv` used by `SpqrSendVDecArmKU` (`[8]`, `[9]`, `[10]`) and
`SpqrSendVDecArmHR` (`[25]`). -/
@[expose] def cliSpqrSendCalleesWithMlKem {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) : CalleeEnv :=
  calleeEnvOfList pl cliSpqrSendMachCFG.symSigs
    (cliSpqrSendCalleeList pl m F K B abortPre callocStack
      (fun s => s = abiCallSpec 1 1 mlkemPk1Spec)
      (fun s => s = abiCallSpec 1 1 mlkemPk2Spec)
      (fun s => ∃ seedPtr sretPtr dqSeed seed,
        s = abiCallSpecSret 1 0 (mlkemFromSeedCallSpec K seedPtr sretPtr dqSeed seed B.mlkemFromSeedStack))
      (fun s => ∃ hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand,
        s = abiCallSpecSret 7 0 (mlkemEncaps1CallSpec K hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand B.mlkemEncaps1Stack)))

/-- Parametric `CalleeEnv` enabling ML-KEM entries (`[8]`, `[9]`, `[10]`, `[25]`) iff `useMlKem = true`. -/
@[expose] def cliSpqrSendCalleesFor {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool) : CalleeEnv :=
  calleeEnvOfList pl cliSpqrSendMachCFG.symSigs
    (cliSpqrSendCalleeList pl m F K B abortPre callocStack
      (fun s => useMlKem = true ∧ s = abiCallSpec 1 1 mlkemPk1Spec)
      (fun s => useMlKem = true ∧ s = abiCallSpec 1 1 mlkemPk2Spec)
      (fun s => useMlKem = true ∧ ∃ seedPtr sretPtr dqSeed seed,
        s = abiCallSpecSret 1 0 (mlkemFromSeedCallSpec K seedPtr sretPtr dqSeed seed B.mlkemFromSeedStack))
      (fun s => useMlKem = true ∧ ∃ hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand,
        s = abiCallSpecSret 7 0 (mlkemEncaps1CallSpec K hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand B.mlkemEncaps1Stack)))

private theorem wpOpStep_mono_callees {c1 c2 : CalleeEnv} {ab : AllocaId → BitVec 64}
    (hsym : c1.symAddr = c2.symAddr)
    (hcall : ∀ sym s, c1.hasCall sym s → c2.hasCall sym s)
    (haddr : ∀ a s, c1.hasCallAddr a s → c2.hasCallAddr a s)
    {op env P} {k : List Val → SepProp → Prop}
    (h : VDec.IR.wpOpStep c1 ab op env P k) : VDec.IR.wpOpStep c2 ab op env P k := by
  cases op with
  | pure _ _ => simpa only [VDec.IR.wpOpStep, hsym] using h
  | call sym argIdxs retCount vretCount =>
    cases vretCount with
    | zero =>
      rcases h with ⟨spec, R, hc, hpre, hk⟩
      exact ⟨spec, R, hcall sym spec hc, hpre, hk⟩
    | succ _ =>
      rcases h with ⟨spec, R, hc, hpre, hk⟩
      exact ⟨spec, R, hcall sym spec hc, hpre, hk⟩
  | callIndirect targetIdx argIdxs retCount isSret vargCount vretCount =>
    cases vargCount <;> cases vretCount
    · rcases h with ⟨spec, R, hc, hs, hpre, hk⟩
      exact ⟨spec, R, haddr _ spec hc, hs, hpre, hk⟩
    · rcases h with ⟨spec, R, hc, hs, hva, hvr, hpre, hk⟩
      exact ⟨spec, R, haddr _ spec hc, hs, hva, hvr, hpre, hk⟩
    · rcases h with ⟨spec, R, hc, hs, hva, hvr, hpre, hk⟩
      exact ⟨spec, R, haddr _ spec hc, hs, hva, hvr, hpre, hk⟩
    · rcases h with ⟨spec, R, hc, hs, hva, hvr, hpre, hk⟩
      exact ⟨spec, R, haddr _ spec hc, hs, hva, hvr, hpre, hk⟩
  | _ => exact h

private theorem wpOps_mono_callees {c1 c2 : CalleeEnv} {ab : AllocaId → BitVec 64}
    (hsym : c1.symAddr = c2.symAddr)
    (hcall : ∀ sym s, c1.hasCall sym s → c2.hasCall sym s)
    (haddr : ∀ a s, c1.hasCallAddr a s → c2.hasCallAddr a s)
    {ops env P} {k : List Val → SepProp → Prop}
    (h : wpOps c1 ab ops env P k) : wpOps c2 ab ops env P k := by
  induction h with
  | nil hk => exact .nil hk
  | step hstep _ ih => exact .step (wpOpStep_mono_callees hsym hcall haddr hstep) ih
  | conseq hp _ ih => exact .conseq hp ih
  | bupd _ ih => exact .bupd ih
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih

private theorem wpTerm_mono_callees {c1 c2 : CalleeEnv}
    (hcall : ∀ sym s, c1.hasCall sym s → c2.hasCall sym s)
    (haddr : ∀ a s, c1.hasCallAddr a s → c2.hasCallAddr a s)
    (htail : ∀ sym s, c1.hasTailCall sym s → c2.hasTailCall sym s)
    {onJump onRet onTailRet t env P allocas ab}
    (h : VDec.IR.wpTerm c1 onJump onRet t env P allocas ab onTailRet) :
    VDec.IR.wpTerm c2 onJump onRet t env P allocas ab onTailRet := by
  cases t with
  | tailCall sym _ =>
    cases allocas <;> (rcases h with ⟨spec, R, hc, hpre, hk⟩; exact ⟨spec, R, htail sym spec hc, hpre, hk⟩)
  | callNoRet sym _ =>
    rcases h with ⟨spec, R, hc, hpre, hk⟩
    exact ⟨spec, R, hcall sym spec hc, hpre, hk⟩
  | tailCallIndirect _ _ va vr =>
    cases va <;> cases vr <;> cases allocas
    · rcases h with ⟨spec, R, hc, hs, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hpre, hk⟩
    · rcases h with ⟨spec, R, hc, hs, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hpre, hk⟩
    · rcases h with ⟨spec, R, hc, hs, hva, hvr, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hva, hvr, hpre, hk⟩
    · rcases h with ⟨spec, R, hc, hs, hva, hvr, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hva, hvr, hpre, hk⟩
    · rcases h with ⟨spec, R, hc, hs, hva, hvr, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hva, hvr, hpre, hk⟩
    · rcases h with ⟨spec, R, hc, hs, hva, hvr, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hva, hvr, hpre, hk⟩
    · rcases h with ⟨spec, R, hc, hs, hva, hvr, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hva, hvr, hpre, hk⟩
    · rcases h with ⟨spec, R, hc, hs, hva, hvr, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hva, hvr, hpre, hk⟩
  | _ => exact h

theorem irReaches_mono_callees {fn : VDec.IR.IRFn} {c1 c2 : CalleeEnv}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hsym : c1.symAddr = c2.symAddr)
    (hcall : ∀ sym s, c1.hasCall sym s → c2.hasCall sym s)
    (haddr : ∀ a s, c1.hasCallAddr a s → c2.hasCallAddr a s)
    (htail : ∀ sym s, c1.hasTailCall sym s → c2.hasTailCall sym s)
    {bid args P} (h : IRReaches fn c1 ab post bid args P tailPost) :
    IRReaches fn c2 ab post bid args P tailPost := by
  induction h with
  | conseq hp _ ih => exact .conseq hp ih
  | bupd hp _ ih => exact .bupd hp ih
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih
  | step_block hget hblk _ ih =>
    refine VDec.IR.IRReachesCore.step_block hget ?_ ih
    dsimp only [VDec.IR.wpBlock] at hblk ⊢
    refine wpOps_mono_callees hsym hcall haddr (VDec.IR.wpOps_mono (fun _ _ ht => wpTerm_mono_callees hcall haddr htail ht) hblk)

private theorem calleePredAt_mono :
    ∀ {xs ys : List (VDec.IR.IRCallSpec → Prop)},
      List.Forall₂ (fun P Q => ∀ s, P s → Q s) xs ys →
      ∀ sym s, VDec.Lift.calleePredAt xs sym s → VDec.Lift.calleePredAt ys sym s
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, .cons hp _, 0, s, h => hp s h
  | _ :: _, _ :: _, .cons _ hrest, sym + 1, s, h => calleePredAt_mono hrest sym s h

private theorem calleePredAt_cliSpqrSend_mono {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    {p8 p9 p10 p25 q8 q9 q10 q25 : VDec.IR.IRCallSpec → Prop}
    (h8 : ∀ s, p8 s → q8 s) (h9 : ∀ s, p9 s → q9 s)
    (h10 : ∀ s, p10 s → q10 s) (h25 : ∀ s, p25 s → q25 s) :
    ∀ sym s,
      VDec.Lift.calleePredAt (cliSpqrSendCalleeList pl m F K B abortPre callocStack p8 p9 p10 p25) sym s →
      VDec.Lift.calleePredAt (cliSpqrSendCalleeList pl m F K B abortPre callocStack q8 q9 q10 q25) sym s := by
  refine calleePredAt_mono ?_
  unfold cliSpqrSendCalleeList
  refine .cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h)
    (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h)
    (.cons h8 (.cons h9 (.cons h10
    (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h)
    (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h)
    (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h)
    (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons h25 ?_)))))))))))))))))))))))))
  repeat first | exact .nil | refine .cons (fun _ h => h) ?_

theorem irReaches_cliSpqrSend_to_for {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {bid args P}
    (h : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab post bid args P tailPost) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesFor pl m F K B abortPre callocStack useMlKem) ab post bid args P tailPost :=
  let hm := calleePredAt_cliSpqrSend_mono pl m F K B abortPre callocStack
    (fun _ => False.elim) (fun _ => False.elim) (fun _ => False.elim) (fun _ => False.elim)
  irReaches_mono_callees
    (c1 := cliSpqrSendCallees pl m F K B abortPre callocStack)
    (c2 := cliSpqrSendCalleesFor pl m F K B abortPre callocStack useMlKem)
    rfl hm (fun _ _ h => h) hm h

theorem irReaches_cliSpqrSend_to_withMlKem {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {bid args P}
    (h : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab post bid args P tailPost) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack) ab post bid args P tailPost :=
  let hm := calleePredAt_cliSpqrSend_mono pl m F K B abortPre callocStack
    (fun _ => False.elim) (fun _ => False.elim) (fun _ => False.elim) (fun _ => False.elim)
  irReaches_mono_callees
    (c1 := cliSpqrSendCallees pl m F K B abortPre callocStack)
    (c2 := cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack)
    rfl hm (fun _ _ h => h) hm h

theorem irReaches_cliSpqrSendWithMlKem_to_for {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {bid args P}
    (h : IRReaches cliSpqrSendIR (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack) ab post bid args P tailPost) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesFor pl m F K B abortPre callocStack true) ab post bid args P tailPost :=
  let hm := calleePredAt_cliSpqrSend_mono pl m F K B abortPre callocStack
    (fun _ h => ⟨rfl, h⟩) (fun _ h => ⟨rfl, h⟩) (fun _ h => ⟨rfl, h⟩) (fun _ h => ⟨rfl, h⟩)
  irReaches_mono_callees
    (c1 := cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack)
    (c2 := cliSpqrSendCalleesFor pl m F K B abortPre callocStack true)
    rfl hm (fun _ _ h => h) hm h

theorem cliSpqrSendCalleesFor_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (callocStack hookStack calleeStack : Nat) (abortPre : SepProp) (useMlKem : Bool)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hml : useMlKem = true → allowMlKem)
    (hs_dec : B.decodeStateStack ≤ calleeStack) (hs_fpb : B.statesFromPbStack ≤ calleeStack)
    (hs_nc : 64 + B.nextChunkStack ≤ calleeStack)
    (hs_ku : keysUnsampledArmStack m B ≤ calleeStack)
    (hs_hr : headerReceivedArmStack m B callocStack ≤ calleeStack)
    (hs_ch : sendChainCalleeStack m B ≤ calleeStack)
    (hs_mal : m.mallocStackNeed ≤ calleeStack) (hs_176 : 176 ≤ calleeStack) :
    VDec.Lift.CalleeAbiEnv onExit spqrSendCoinsAtom pl ctx calleeStack
      cliSpqrSendMachCFG.symSigs (cliSpqrSendCalleesFor pl m F K B abortPre callocStack useMlKem)
      cliSpqrSendMachCFG.sretSyms := by
  have hdealloc : DeallocOk pl ctx m m.freeStackNeed := deallocOk_of_runtime m deps.runtime hrt_ctx hm_ctx
  have hku : 80 ≤ calleeStack ∧ B.mlkemFromSeedStack ≤ calleeStack ∧ m.mallocStackNeed ≤ calleeStack ∧
      B.authMacHdrStack ≤ calleeStack ∧ 96 + Nat.max 64 m.reallocStackNeed ≤ calleeStack ∧
      B.encodeBytesStack ≤ calleeStack ∧ B.nextChunkStack ≤ calleeStack ∧ m.freeStackNeed ≤ calleeStack := by
    unfold keysUnsampledArmStack at hs_ku; simp only [Nat.max_le] at hs_ku
    rcases hs_ku with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hhr : Nat.max 48 callocStack ≤ calleeStack ∧ B.mlkemEncaps1Stack ≤ calleeStack ∧
      B.hkdfToVecStack ≤ calleeStack ∧ B.authUpdateStack ≤ calleeStack := by
    unfold headerReceivedArmStack at hs_hr; simp only [Nat.max_le] at hs_hr
    rcases hs_hr with ⟨_, h1, h2, _, h3, h4, _, _, _⟩; exact ⟨Nat.max_le.mpr h1, h2, h3, h4⟩
  have hch : 256 + m.freeStackNeed ≤ calleeStack ∧ 352 + m.mallocStackNeed + m.freeStackNeed ≤ calleeStack ∧
      B.chainFromVnStack ≤ calleeStack ∧ B.chainAddEpochStack ≤ calleeStack ∧
      B.chainSendKeyStack ≤ calleeStack ∧ B.msgSerializeStack ≤ calleeStack ∧ B.statesIntoPbStack ≤ calleeStack := by
    unfold sendChainCalleeStack at hs_ch; simp only [Nat.max_le] at hs_ch
    rcases hs_ch with ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hrv : 96 + ratchetRawVecSubStackNeed m ≤ calleeStack := by
    unfold ratchetRawVecSubStackNeed
    have h1 : 96 + m.mallocStackNeed ≤ calleeStack := by omega
    have h2 : 96 + Nat.max 64 m.reallocStackNeed ≤ calleeStack := hku.2.2.2.2.1
    simp only [Nat.max_eq_max] at h2 ⊢; omega
  have hcoins_ctx : ctx ⊢ CoinsCodeCtx pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hnoVen : ∀ (sym : AtomSep.ObjLink.TargetRef) (r : AtomSep.ObjLink.RelocSite),
      r ∈ spqrSendCoinsAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym →
      pl.veneerAt spqrSendCoinsAtom.id r.offset = none :=
    fun _ r _ _ _ => hpl.no_veneers spqrSendCoinsAtom.id r.offset
  refine calleeAbiEnv_ofList fun idx _ h => ?_
  match idx with
  | 0 =>
    cases h; exact calleeEntryOk_abi rfl (hnoVen _) fun _ ⟨pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [rdlAllocSpec]; exact hs_mal, deps.runtime.rust_alloc_ok m pa sa hrt_ctx hm_ctx⟩
  | 1 =>
    cases h; exact calleeEntryOk_abi rfl (hnoVen _) fun _ ⟨ptr, req, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [freeBlockNoRefundSpec]; omega, dealloc_no_refund_ok m ptr req pa sa m.freeStackNeed hdealloc⟩
  | 2 =>
    cases h; exact calleeEntryOk_abi rfl (hnoVen _) fun _ ⟨pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [rdlAllocZeroedSpec]; exact hhr.1,
        deps.runtime.rust_alloc_zeroed_ok m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa callocStack hrt_ctx (pdeps.calloc_ok pa sa)⟩
  | 3 =>
    cases h; exact calleeEntryOk_abi rfl (hnoVen _) fun _ hs =>
      ⟨_, hs, {}, by dsimp [rustNoAllocShimSpec]; omega, deps.runtime.rust_no_alloc_shim_ok hrt_ctx⟩
  | 4 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨vh, sr, dq, bs, pa, sa, hlen, htight, hs⟩ =>
      ⟨_, hs, {}, by dsimp [spqrDecodeStateSpec]; exact hs_dec, deps.decode_state_ok vh sr dq bs pa sa hlen htight⟩
  | 5 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨vp, sr, dq, vn, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [chainFromVnCallSpec]; exact hch.2.2.1, deps.chain_from_vn_ok vp sr dq vn pa sa⟩
  | 6 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨pp, sr, pb, pa, sa, hst, hs⟩ =>
      ⟨_, hs, {}, by dsimp [statesFromPbSpec]; exact hs_fpb, deps.states_from_pb_ok pp sr pb pa sa hst⟩
  | 7 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨sp, sr, st, pa, sa, hbok, hs⟩ =>
      ⟨_, hs, {}, by dsimp [statesIntoPbSpec]; exact hch.2.2.2.2.2.2, deps.states_into_pb_ok sp sr st pa sa hbok⟩
  | 8 =>
    cases h; exact calleeEntryOk_abi rfl (hnoVen _) fun _ ⟨hu, hs⟩ =>
      ⟨_, hs, {}, by dsimp [mlkemPk1Spec]; omega, pdeps.arms_extra.mlkem_pk1_ok (hml hu)⟩
  | 9 =>
    cases h; exact calleeEntryOk_abi rfl (hnoVen _) fun _ ⟨hu, hs⟩ =>
      ⟨_, hs, {}, by dsimp [mlkemPk2Spec]; omega, pdeps.arms_extra.mlkem_pk2_ok (hml hu)⟩
  | 10 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨hu, sp, sr, dq, seed, hs⟩ =>
      ⟨_, hs, {}, by dsimp [mlkemFromSeedCallSpec]; exact hku.2.1, deps.mlkem_from_seed_ok (hml hu) sp sr dq seed⟩
  | 11 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨uc, sp, sr, enc, enc', dec, ch, pa, sa, hrel, hwf, hnc, hs⟩ =>
      ⟨_, hs, {}, by dsimp [sendChunkBraidTag64Spec]; exact hs_nc,
        pdeps.arms_extra.ct1_sampled_send_ct1_chunk_tag64_ok uc sp sr enc enc' dec ch pa sa hrel hwf hnc⟩
  | 12 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨uc, sp, sr, enc, enc', dec, ch, pa, sa, hrel, hwf, hnc, hs⟩ =>
      ⟨_, hs, {}, by dsimp [sendChunkBraidSpec]; exact hs_nc,
        deps.header_sent_send_ek_chunk_ok uc sp sr enc enc' dec ch pa sa hrel hwf hnc⟩
  | 13 =>
    cases h; exact calleeEntryOk_abi rfl (hnoVen _) fun _ ⟨sp, kp, dq, auth, ep, k, pa, sa, hr, hk, hs⟩ =>
      ⟨_, hs, {}, by dsimp [authUpdateCallSpec]; exact hhr.2.2.2, deps.auth_update_ok sp kp dq auth ep k pa sa hr hk⟩
  | 14 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨sp, hp, sr, dqs, dqh, auth, ep, hdr, mac, pa, sa, hlen, hs⟩ =>
      ⟨_, hs, {}, by dsimp [authMacHdrCallSpec]; exact hku.2.2.2.1, deps.auth_mac_hdr_ok sp hp sr dqs dqh auth ep hdr mac pa sa hlen⟩
  | 15 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨tl, sp, sr, enc, enc', ch, pa, sa, hrel, hwf, hnc, hs⟩ =>
      ⟨_, hs, {}, by dsimp [sendChunkSingleSpec]; exact hs_nc,
        deps.ek_recv_ct1_sampled_send_ct1_chunk_ok tl sp sr enc enc' ch pa sa hrel hwf hnc⟩
  | 16 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨tl, sp, sr, enc, enc', ch, pa, sa, hrel, hwf, hnc, hs⟩ =>
      ⟨_, hs, {}, by dsimp [sendChunkSingleSpec]; exact hs_nc,
        deps.ct1_recv_send_ek_chunk_ok tl sp sr enc enc' ch pa sa hrel hwf hnc⟩
  | 17 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨mp, sr, dq, msg, i, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [messageSerializeCallSpec]; exact hch.2.2.2.2.2.1, deps.message_serialize_ok mp sr dq msg i pa sa⟩
  | 18 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨tl, sp, sr, enc, enc', ch, pa, sa, hrel, hwf, hnc, hs⟩ =>
      ⟨_, hs, {}, by dsimp [sendChunkSingleSpec]; exact hs_nc,
        deps.ct2_sampled_send_ct2_chunk_ok tl sp sr enc enc' ch pa sa hrel hwf hnc⟩
  | 19 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨pp, sr, pb, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [chainFromPbSpec]; exact hch.1, deps.chain_from_pb_ok pp sr pb pa sa⟩
  | 20 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨sp, sr, ch, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [chainIntoPbSpec]; exact hch.2.1, deps.chain_into_pb_ok sp sr ch pa sa⟩
  | 21 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨sp, sr, ch, ch', ep, res, pa, sa, hs⟩ | ⟨sp, sr, ch, ep, pa, sa, hs⟩
      · exact ⟨_, hs, {}, by dsimp [chainSendKeyCallSpec]; exact hch.2.2.2.2.1, deps.chain_send_key_ok sp sr ch ch' ep res pa sa⟩
      · exact ⟨_, hs, {}, by dsimp [chainSendKeyPanicSpec]; exact hch.2.2.2.2.1, pdeps.chain_send_key_panic sp sr ch ep pa sa⟩
  | 22 =>
    cases h; exact calleeEntryOk_abi rfl (hnoVen _) fun _ ⟨sp, ep, ch, ch', es, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [chainAddEpochCallSpec]; exact hch.2.2.2.1, deps.chain_add_epoch_ok sp ep ch ch' es pa sa⟩
  | 23 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨tl, sp, sr, enc, enc', ch, pa, sa, hrel, hwf, hnc, hs⟩ =>
      ⟨_, hs, {}, by dsimp [sendChunkSingleSpec]; exact hs_nc,
        pdeps.arms_extra.keys_sampled_send_hdr_chunk_68_ok tl sp sr enc enc' ch pa sa hrel hwf hnc⟩
  | 24 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨sp, ip, infp, sr, dqs, dqi, dqinf, salt, ikm, info, len, pa, sa, hlen, hs⟩ =>
      ⟨_, hs, {}, by dsimp [hkdfToVecCallSpec]; exact hhr.2.2.1,
        deps.hkdf_to_vec_ok sp ip infp sr dqs dqi dqinf salt ikm info len pa sa hlen⟩
  | 25 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ ⟨hu, hp, rp, esp, ssp, sr, dqh, dqr, hdr, rand, hs⟩ =>
      ⟨_, hs, {}, by dsimp [mlkemEncaps1CallSpec]; exact hhr.2.1, deps.mlkem_encaps1_ok (hml hu) hp rp esp ssp sr dqh dqr hdr rand⟩
  | 26 => cases h; exact calleeEntryOk_data
  | 27 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨ep, cp, enc, enc', ch, pa, sa, hwf, hnc, hs⟩ | ⟨ep, cp, enc, enc', ch, pa, sa, hwf, hnc, hs⟩
      · exact ⟨_, hs, {}, by dsimp [polyEncoderNextChunkPtrSpec]; exact hku.2.2.2.2.2.2.1,
          deps.poly_next_chunk_ok ep cp enc enc' ch pa sa hwf hnc⟩
      · exact ⟨_, hs, {}, by dsimp [polyEncoderNextChunkTag64PtrSpec]; exact hku.2.2.2.2.2.2.1,
          pdeps.arms_extra.poly_next_chunk_tag64_ok ep cp enc enc' ch pa sa hwf hnc⟩
  | 28 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨sr, mp, dq, msg, res, pa, sa, hs⟩ | ⟨sr, mp, dq, msg, res, pa, sa, hs⟩
      · exact ⟨_, hs, {}, by dsimp [polyEncoderEncodeBytesCallSpec]; exact hku.2.2.2.2.2.1,
          deps.poly_encode_bytes_ok sr mp dq msg res pa sa⟩
      · exact ⟨_, hs, {}, by dsimp [polyEncoderEncodeBytesTag64CallSpec]; exact hku.2.2.2.2.2.1,
          pdeps.arms_extra.poly_encode_bytes_tag64_ok sr mp dq msg res pa sa⟩
  | 29 =>
    cases h; exact calleeEntryOk_abi rfl (hnoVen _) fun _ ⟨dq, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [memcpyUninitSpec]; omega,
        AbiCallOk.mono_ctx (Entails.trans hcoins_ctx (by unfold CoinsCodeCtx; sep_cancel)) (memcpy_uninit_sym_ok dq bs hpl.sym_memcpy)⟩
  | 30 =>
    cases h; exact calleeEntryOk_abi rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨dq, dst, np, len, tape, hs⟩ | ⟨dq, dst, np, old, tape, hs⟩
      · exact ⟨_, hs, {}, by dsimp [coinsFillUninitSpec]; omega,
          coins_fill_uninit_sym_ok dq dst np len tape hpl.coins hcoins_ctx⟩
      · exact ⟨_, hs, {}, by dsimp [coinsFillSpec]; omega,
          coins_fill_sym_ok dq dst np old tape hpl.coins hcoins_ctx⟩
  | 31 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨ptr, opt, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [dropGlueFixedSpec]; omega,
        drop_opt_pb_poly_encoder_fixed_ok m ptr opt pa sa m.freeStackNeed hpl hctx hdealloc⟩
  | 32 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨ptr, opt, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [dropGlueFixedSpec]; omega,
        drop_opt_pb_ct1_sent_fixed_ok m ptr opt pa sa m.freeStackNeed hpl hctx hdealloc⟩
  | 33 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨ptr, pb, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [dropGlueFixedSpec]; omega,
        drop_pb_chain_fixed_ok m ptr pb pa sa m.freeStackNeed hpl hctx hdealloc⟩
  | 34 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨ptr, st, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [dropGlueFixedSpec]; omega,
        drop_states_fixed_ok m ptr st pa sa m.freeStackNeed hpl hctx hdealloc⟩
  | 35 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨bp, es, pa, sa, hs⟩ | ⟨bp, pa, sa, hs⟩
      · exact ⟨_, hs, {}, by dsimp [dropSliceChainEpochFixedSpec]; omega,
          drop_slice_chain_epoch_fixed_ok m bp es pa sa m.freeStackNeed hpl hctx hdealloc⟩
      · exact ⟨_, hs, {}, by dsimp [dropSliceChainEpochEmptySpec]; omega,
          drop_slice_chain_epoch_empty_ok m bp pa sa m.freeStackNeed hpl hctx hdealloc⟩
  | 36 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨val, vp, bp, cap, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodeVarintCapSpec]; omega,
        ratchet_encode_varint_cap_atom_ok val vp bp cap bs hctx⟩
  | 37 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨tag, p, vp, bp, cap, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostMsgEncodeChainParamsCapSpec]; omega,
        msg_enc_chain_params_cap_atom_ok tag p vp bp cap bs hpl hctx⟩
  | 38 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨mp, vp, bp, dq, a, cap, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostMsgEncodeFixedTagCapSpec]; omega,
        msg_enc_authenticator_cap_atom_ok m.Block mp vp bp dq a cap bs hpl hctx⟩
  | 39 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨tag, mp, vp, bp, dq, pb, cap, bs, hs⟩ | ⟨tag, mp, vp, bp, dq, pb, cap, bs, hs⟩
      · exact ⟨_, hs, {}, by dsimp [prostMsgEncodeDynTagCapSpec]; omega,
          msg_enc_poly_decoder_cap_atom_ok m.Block tag mp vp bp dq pb cap bs hpl hctx (enc_len_poly_decoder_ok m.Block mp dq pb hctx)⟩
      · have hlen_eq : PolynomialDecoder.encodedLen (protoPolyDecoderToPb pb) = SpqrSendEncodedLenBridge.protoPolyDecoderEncodedLen pb := by
          rw [polyDecoder_encodedLen_eq]; rfl
        have hok := enc_len_proto_poly_decoder_ok (onExit := onExit) m.Block mp dq pb hctx
        rw [← hlen_eq] at hok
        exact ⟨_, hs, {}, by dsimp [prostMsgEncodeDynTagCapSpec]; omega,
          msg_enc_proto_poly_decoder_cap_atom_ok m.Block tag mp vp bp dq pb cap bs hpl hctx hok⟩
  | 40 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨mp, vp, bp, dq, pb, cap, bs, hs⟩ | ⟨mp, vp, bp, dq, pb, cap, bs, hs⟩
      · exact ⟨_, hs, {}, by dsimp [prostMsgEncodeFixedTagCapSpec]; omega,
          msg_enc_poly_encoder_cap_atom_ok m.Block mp vp bp dq pb cap bs hpl hctx (enc_len_poly_encoder_ok m.Block mp dq pb hctx)⟩
      · have hlen_eq : PolynomialEncoder.encodedLen (protoPolyEncoderToPb pb) = SpqrSendEncodedLenBridge.protoPolyEncoderEncodedLen pb := by
          rw [polyEncoder_encodedLen_eq]; rfl
        have hok := enc_len_proto_poly_encoder_ok (onExit := onExit) m.Block mp dq pb hctx
        rw [← hlen_eq] at hok
        exact ⟨_, hs, {}, by dsimp [prostMsgEncodeFixedTagCapSpec]; omega,
          msg_enc_proto_poly_encoder_cap_atom_ok m.Block mp vp bp dq pb cap bs hpl hctx hok⟩
  | 41 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨tag, mp, vp, bp, dq, ed, cap, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostMsgEncodeDynTagCapSpec]; omega,
        msg_enc_epoch_direction_cap_atom_ok m.Block tag mp vp bp dq ed cap bs hpl hctx⟩
  | 42 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨mp, vp, bp, dq, u, cap, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostMsgEncodeFixedTagCapSpec]; omega,
        msg_enc_ek_sent_ct1_received_cap_atom_ok m.Block mp vp bp dq u cap bs hpl hctx (enc_len_uc_ek_sent_ct1_recv_ok m.Block mp dq u hctx)⟩
  | 43 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨mp, vp, bp, dq, u, cap, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostMsgEncodeFixedTagCapSpec]; omega,
        msg_enc_ct1_sent_cap_atom_ok m.Block mp vp bp dq u cap bs hpl hctx (enc_len_uc_ct1_sent_ok m.Block mp dq u hctx)⟩
  | 44 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, oc, bs, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [ratchetDoReserveSpec]; exact hrv,
        ratchet_do_reserve_ok m sp oc bs pa sa hpl hctx hrt_ctx hm_ctx deps.runtime⟩
  | 45 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_uc_ct1_sent_ek_recv_ok m.Block sp dq v hctx⟩
  | 46 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_uc_ct2_sent_ok m.Block sp dq v hctx⟩
  | 47 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_epoch_ok m.Block sp dq v hctx⟩
  | 48 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_uc_keys_unsampled_ok m.Block sp dq v hctx⟩
  | 49 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨sp, dq, v, hs⟩ | ⟨sp, dq, v, hs⟩
      · exact ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_poly_encoder_ok m.Block sp dq v hctx⟩
      · have hlen_eq : PolynomialEncoder.encodedLen (protoPolyEncoderToPb v) = SpqrSendEncodedLenBridge.protoPolyEncoderEncodedLen v := by
          rw [polyEncoder_encodedLen_eq]; rfl
        have hok := enc_len_proto_poly_encoder_ok (onExit := onExit) m.Block sp dq v hctx
        rw [← hlen_eq] at hok
        exact ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, hok⟩
  | 50 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_uc_header_recv_ok m.Block sp dq v hctx⟩
  | 51 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_v1_state_ok m.Block sp dq v hpl hctx⟩
  | 52 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_chain_ok m.Block sp dq v hpl hctx⟩
  | 53 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_ch_ct1_sampled_ok m.Block sp dq v hpl hctx⟩
  | 54 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_uc_ct1_sent_ok m.Block sp dq v hctx⟩
  | 55 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_uc_header_sent_ok m.Block sp dq v hctx⟩
  | 56 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨sp, dq, v, hs⟩ | ⟨sp, dq, v, hs⟩
      · exact ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_poly_decoder_ok m.Block sp dq v hctx⟩
      · have hlen_eq : PolynomialDecoder.encodedLen (protoPolyDecoderToPb v) = SpqrSendEncodedLenBridge.protoPolyDecoderEncodedLen v := by
          rw [polyDecoder_encodedLen_eq]; rfl
        have hok := enc_len_proto_poly_decoder_ok (onExit := onExit) m.Block sp dq v hctx
        rw [← hlen_eq] at hok
        exact ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, hok⟩
  | 57 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_ch_header_sent_ok m.Block sp dq v hpl hctx⟩
  | 58 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_uc_ek_sent_ok m.Block sp dq v hctx⟩
  | 59 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_uc_ek_sent_ct1_recv_ok m.Block sp dq v hctx⟩
  | 60 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ ⟨sp, dq, v, hs⟩ =>
      ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_uc_no_header_recv_ok m.Block sp dq v hctx⟩
  | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 =>
    cases h; exact calleeEntryOk_data
  | _ + 76 => cases h

/-! ## 2. Shared Epilogue & Exit Block Lemmas (`B99..B102`, `B14`) -/

theorem b102_ret_ok (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (retQ : List Val → SepProp) (P : SepProp) (hP : P ⊢ |==> retQ []) :
    IRReaches cliSpqrSendIR callees ab retQ 102 [] P := by
  ir_sep_apply hP; ir_enter; exact Entails.of_eq (sepConj_emp _)

private theorem ptsTo_merge_uninit_8 (p : BitVec 64) (v : BitVec 64) (tail : List (BitVec 8))
    (hlen : tail.length = 72) :
    (ptsToU64 p .full v ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p 0x50 := by
  have h1 : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
    unfold ptsToU64
    simpa [leBytes64] using ptsTo_uninit_of_full p (leBytes64 v)
  have h2 : ptsTo (p + 8#64) .full tail ⊢ |==> ptsToUninit (p + 8#64) 72 := by
    rw [← hlen]; exact ptsTo_uninit_of_full _ _
  have h3 : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 72) = ptsToUninit p 0x50 :=
    (@ptsToUninit_add p 8 72 (by omega)).symm
  exact Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono (Entails.of_eq h3)))

theorem b100_drop_chain_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optCh : Option ChainPB) (pa sa : Nat) (R : SepProp)
    (hret : (ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ []) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 100 []
      (OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗ m.Heap pa sa ∗ R) := by
  cases optCh with
  | none =>
    ir_enter
    dsimp only [OptChainPBOwn]
    ir_exists tail
    ir_pure_left ⟨_, htail_len⟩
    ir_steps
    ir_branch_bv hbr
    · ir_sep_rw [ptsTo_merge_uninit_8 (ab 0 + 0x60#64) Protocol.DefsLayout.vecNoneNicheWord tail htail_len]
      exact b102_ret_ok _ _ _ _ (Entails.trans (by sep_perm) hret)
    · exfalso; simp [Protocol.DefsLayout.vecNoneNicheWord] at hbr
  | some ch =>
    ir_enter
    dsimp only [OptChainPBOwn, ChainPBOwn]
    ir_exists cap
    ir_exists bufPtr
    ir_pure_left hch
    ir_steps
    ir_branch_bv hbr
    · exfalso
      have hne : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
        have := hch.2.2.1; bv_omega
      exact hne (by simpa using hbr)
    · ir_enter
      have hpack :
          (ptsToU64 (ab 0 + 0x60#64) .full (BitVec.ofNat 64 cap) ∗
           ptsToU64 (ab 0 + 0x60#64 + 8#64) .full bufPtr ∗
           ptsToU64 (ab 0 + 0x60#64 + 0x10#64) .full (BitVec.ofNat 64 ch.links.length) ∗
           (if cap = 0 then emp else
             SpqrSendDefs.ChainEpochPBSliceOwn m.Block bufPtr .full ch.links ∗
             (if Dfrac.full = .full then
                ptsToUninit (bufPtr + BitVec.ofNat 64 (ch.links.length * 112)) ((cap - ch.links.length) * 112) ∗
                m.Block bufPtr (cap * 112)
              else emp)) ∗
           SpqrByteVecOwn m.Block (ab 0 + 0x60#64 + 0x18#64) .full ch.nextRoot ∗
           ptsToU64 (ab 0 + 0x60#64 + 0x30#64) .full ch.currentEpoch ∗
           ptsToU64 (ab 0 + 0x60#64 + 0x38#64) .full ch.sendEpoch ∗
           SpqrSendDefs.OptChainParamsPBOwn (ab 0 + 0x60#64 + 0x40#64) .full ch.params ∗
           ptsToU32 (ab 0 + 0x60#64 + 0x4c#64) .full ch.direction) ⊢
          ChainPBOwn m.Block (ab 0 + 0x60#64) .full ch := by
        unfold ChainPBOwn
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        exact pure_sepConj_intro_left hch Entails.rfl
      ir_sep_rw [hpack]
      ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x60#64) 0x50 (ChainPBOwn m.Block (ab 0 + 0x60#64) .full ch) pa sa (48 + m.freeStackNeed))
      · ir_steps; exact b102_ret_ok _ _ _ _ (Entails.trans (by sep_perm) hret)
      · exact ⟨ab 0 + 0x60#64, ch, pa, sa, rfl⟩

theorem b99_check_chain_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (x23 : BitVec 64) (optCh : Option ChainPB) (pa sa : Nat) (R : SepProp)
    (hret_skip : x23 + 1#64 ≠ 0#64 → (OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ [])
    (hret_drop : x23 + 1#64 = 0#64 → (ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ []) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  ir_branch_bv hbr
  · exact b102_ret_ok _ _ _ _ (hret_skip (by simpa using hbr))
  · exact b100_drop_chain_ok pl m F K B abortPre callocStack ab retQ optCh pa sa R (hret_drop (by simpa using hbr))

end LibsignalBinary.Proofs.Cli.SpqrSendVDecBase
