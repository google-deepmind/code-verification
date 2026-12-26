/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble

/-!
# Shared SPQR v1.6.0 Symbols & Binary Representation Predicates (`LibsignalBinary.Proofs.Spqr.Defs`)

Defines canonical symbol constants (all 32 `SpqrAtoms` exports plus external `Runtime`, `Wire`,
`Crypto`, `VerifiedLibraries`, and `Cli` callees), Rust heap/stack ownership predicates mapped
1-to-1 to `CryptoVerification.LibsignalSpqrV1`, and reusable separation-logic framing lemmas for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Defs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_mono_right bupd_frame_l bupd_frame_r ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt SortedSetPt Poly Point EncoderState PolyEncoder ProtoPolynomialEncoder
  PolyDecoder ProtoPolynomialDecoder Chunk Authenticator ProtoAuthenticator
  ChainParams ChainParamsPB Direction Version Error Params Recv
  ChainEpochDirection EpochDirectionPB ChainEpoch ChainEpochPB Chain ChainPB
  VersionNegotiationPB Message spqrPolyApi
)

/-! ## 1. All 32 Exported `SpqrAtoms` Symbol Constants (`spqr.toml`) -/

@[expose] def spqrDecodeVarintSlowSym : String :=
  "_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqr"

@[expose] def spqrDecodeStateSym : String :=
  "_RNvCs9vWyNfiRYgx_4spqr12decode_state"

@[expose] def spqrInitialStateSym : String :=
  "_RNvCs9vWyNfiRYgx_4spqr13initial_state"

@[expose] def spqrChainFromVnSym : String :=
  "_RNvCs9vWyNfiRYgx_4spqr30chain_from_version_negotiation"

@[expose] def spqrRecvSym : String :=
  "_RNvCs9vWyNfiRYgx_4spqr4recv"

@[expose] def spqrStatesFromPbSym : String :=
  "_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pb"

@[expose] def spqrStatesIntoPbSym : String :=
  "_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pb"

@[expose] def spqrCt1SampledSendCt1ChunkSym : String :=
  "_RNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct1Sampled14send_ct1_chunk"

@[expose] def spqrHeaderSentSendEkChunkSym : String :=
  "_RNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_10HeaderSent13send_ek_chunk"

@[expose] def spqrAuthUpdateSym : String :=
  "_RNvMs1_NtCs9vWyNfiRYgx_4spqr13authenticatorNtB5_13Authenticator6update"

@[expose] def spqrAuthMacHdrSym : String :=
  "_RNvMs1_NtCs9vWyNfiRYgx_4spqr13authenticatorNtB5_13Authenticator7mac_hdr"

@[expose] def spqrEkRecvCt1SampledSendCt1ChunkSym : String :=
  "_RNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_20EkReceivedCt1Sampled14send_ct1_chunk"

@[expose] def spqrCt1RecvSendEkChunkSym : String :=
  "_RNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_11Ct1Received13send_ek_chunk"

@[expose] def spqrMessageSerializeSym : String :=
  "_RNvMs2_NtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB7_7Message9serialize"

@[expose] def spqrVecDequeChainEpochGrowSym : String :=
  "_RNvMs3_NtNtCshlmZ2E5RoO1_5alloc11collections9vec_dequeINtB5_8VecDequeNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochE4growB19_"

@[expose] def spqrCt2SampledSendCt2ChunkSym : String :=
  "_RNvMs3_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct2Sampled14send_ct2_chunk"

@[expose] def spqrGrowOneChainEpochSym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochE8grow_oneBQ_"

@[expose] def spqrGrowOnePtSym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBS_"

@[expose] def spqrGrowOnePolySym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4PolyE8grow_oneBS_"

@[expose] def spqrGrowOneGf16Sym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf4GF16E8grow_oneBS_"

@[expose] def spqrGrowOnePtSliceSym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecRSNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBU_"

@[expose] def spqrChainFromPbSym : String :=
  "_RNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain7from_pb"

@[expose] def spqrChainIntoPbSym : String :=
  "_RNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain7into_pb"

@[expose] def spqrChainSendKeySym : String :=
  "_RNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain8send_key"

@[expose] def spqrChainAddEpochSym : String :=
  "_RNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain9add_epoch"

@[expose] def spqrKeysSampledSendHdrChunkSym : String :=
  "_RNvMs_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB4_11KeysSampled14send_hdr_chunk"

@[expose] def spqrHkdfToVecSym : String :=
  "_RNvNtCs9vWyNfiRYgx_4spqr3kdf11hkdf_to_vec"

@[expose] def spqrErrorFmtSym : String :=
  "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt"

@[expose] def spqrPolyEncoderNextChunkSym : String :=
  "_RNvXsl_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoderNtB7_7Encoder10next_chunk"

@[expose] def spqrPolyEncoderEncodeBytesSym : String :=
  "_RNvXsl_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoderNtB7_7Encoder12encode_bytes"

@[expose] def spqrPolyDecoderDecodedMsgSym : String :=
  "_RNvXso_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoderNtB7_7Decoder15decoded_message"

@[expose] def spqrPolyDecoderAddChunkSym : String :=
  "_RNvXso_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoderNtB7_7Decoder9add_chunk"

/-! ## 2. External Callee Symbol Constants (`Runtime`, `Wire`, `Crypto`, `Cli`, `Std`) -/

@[expose] def extRustAllocSym : String := "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
@[expose] def extRustDeallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
@[expose] def extRustReallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"
@[expose] def extRustAllocZeroedSym : String := "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed"
@[expose] def extRustNoAllocShimSym : String := "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
@[expose] def extGrowOneU8Sym : String := "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7_"
@[expose] def extGrowOneVecU8Sym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3std"
@[expose] def extRawVecHandleErrorSym : String := "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"

@[expose] def extSha256CompressSym : String := "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256"
@[expose] def extLibcruxHmacSym : String := "_RNvCshkD2QSGMpml_12libcrux_hmac4hmac"
@[expose] def extGetauxvalHwcapSym : String := "_RNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcap"
@[expose] def extMlKemValidatePkSym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytes"
@[expose] def extMlKemEncaps2Sym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2"
@[expose] def extMlKemDecapsSym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_key"

@[expose] def extProstDecodeErrorFromSym : String :=
  "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from"
@[expose] def extProstDecodeErrorPushSym : String :=
  "_RNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4push"
@[expose] def extBytesFromVecSym : String :=
  "_RNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4from"
@[expose] def extBytesMutReserveInnerSym : String :=
  "_RNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_inner"
@[expose] def extBytesMutSharedVtableSym : String :=
  "_RNvNtCs4UbzI4zCyis_5bytes9bytes_mut13SHARED_VTABLE"
@[expose] def extBytesPanicAdvanceSym : String :=
  "_RNvCs4UbzI4zCyis_5bytes13panic_advance"

@[expose] def extMaxLogLevelFilterSym : String := "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER"
@[expose] def extGlobalLoggerLogSym : String :=
  "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"

@[expose] def extFmtWriteSym : String := "_RNvNtCs2kXltWtc1W_4core3fmt5write"
@[expose] def extFormatterWriteStrSym : String := "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str"
@[expose] def extFormatterPadSym : String := "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad"
@[expose] def extFormatInnerSym : String := "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner"
@[expose] def extDisplayStrSym : String := "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt"
@[expose] def extDisplayU8Sym : String := "_RNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmt"
@[expose] def extDisplayU32Sym : String := "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt"
@[expose] def extDisplayU64Sym : String := "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt"
@[expose] def extOnceCallSym : String :=
  "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call"
@[expose] def extMemcpySym : String := "memcpy"
@[expose] def extMemmoveSym : String := "memmove"
@[expose] def extMemsetSym : String := "memset"

/-! ## 3. Rust `Vec<T>`, `Vec<u8>`, and Niche `Option<Vec<u8>>` Ownership Predicates -/

/-- Niche sentinel `0xffffffffffffffff` (`-1` as signed 64-bit) used at `cap` (`+0x00`) by
`Option<Vec<T>>`, `Option<EpochDirection>`, `Option<Chain>`, `Option<VersionNegotiation>`, and
niche-encoded `Result<Chain, Error>` / `Result<States, Error>`. -/
@[expose] def vecNoneNicheWord : BitVec 64 := 0xffffffffffffffff#64

/-- Generic flat-element Rust `Vec<T>` (`24` B header at `hdrPtr`:
`[cap @ +0x00, ptr @ +0x08, len @ +0x10]`) backed by `block : BitVec 64 → Nat → SepProp`.
Requires `cap < 2 ^ 63` (`isize::MAX` bound, ensuring signed niche checks `cmp cap, #1; b.lt`
and `cmn cap, #1` distinguish `Some` from `None`). -/
@[expose] def SpqrFlatVecOwn (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (hdrPtr : BitVec 64) (dq : Dfrac)
    (elemBytes : List (BitVec 8)) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    let len := elemBytes.length / elemSize
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      elemBytes.length = len * elemSize ∧
      len ≤ cap ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % elemAlign = 0 ∧
      bufPtr.toNat + cap * elemSize ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 len) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr dq elemBytes ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (len * elemSize)) ((cap - len) * elemSize) ∗
          block bufPtr (cap * elemSize)
        else emp))

/-- Rust `Vec<u8>` (`24` B header at `hdrPtr`: `[cap @ +0x00, ptr @ +0x08, len @ +0x10]`). -/
@[expose] def SpqrByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap
        else emp))

/-- Niche-encoded `Option<Vec<u8>>` (`24` B at `hdrPtr`; `None` stores `vecNoneNicheWord` at `+0x00`). -/
@[expose] def SpqrOptByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (opt : Option (List (BitVec 8))) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ tail.length = 16⌝ ∗
      ptsToU64 hdrPtr dq vecNoneNicheWord ∗
      ptsTo (hdrPtr + 8#64) dq tail
  | some bs => SpqrByteVecOwn block hdrPtr dq bs

/-- Indexed array of `Vec<u8>` elements (`24` B per inner `Vec<u8>`). -/
@[expose] def SpqrByteVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) : List (List (BitVec 8)) → SepProp
  | [] => emp
  | v :: vs =>
    SpqrByteVecOwn block basePtr dq v ∗
    SpqrByteVecSliceOwn block (basePtr + 24#64) dq vs

/-- Rust `Vec<Vec<u8>>` (`24` B header at `hdrPtr`, element stride `24` B, align `8`). -/
@[expose] def SpqrNestedByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8))) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
      bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 vecs.length) ∗
    (if cap = 0 then emp
     else SpqrByteVecSliceOwn block bufPtr dq vecs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
          block bufPtr (cap * 24)
        else emp))

/-! ## 4. Authenticator, Polynomials, Erasure Encoder/Decoder, & Chunks -/

/-- `spqr::authenticator::Authenticator` (`48` B = `0x30` at `ptr`:
`root_key: Vec<u8>` at `+0x00..+0x18`, `mac_key: Vec<u8>` at `+0x18..+0x30`). -/
@[expose] def AuthenticatorOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (auth : Authenticator) : SepProp :=
  ⌜ptr.toNat + 48 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq auth.rootKey ∗
  SpqrByteVecOwn block (ptr + 24#64) dq auth.macKey

/-- `pqrpb::Authenticator` (`48` B = `0x30` at `ptr`). -/
@[expose] def ProtoAuthenticatorOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (pb : ProtoAuthenticator) : SepProp :=
  ⌜ptr.toNat + 48 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq pb.rootKey ∗
  SpqrByteVecOwn block (ptr + 24#64) dq pb.macKey

/-- Little-endian byte serialization of `List GF16` (`2` B per element in memory). -/
@[expose] def gf16ListLeBytes (xs : List GF16) : List (BitVec 8) :=
  xs.flatMap fun g => leBytes16 g.value

theorem gf16ListLeBytes_length (xs : List GF16) :
    (gf16ListLeBytes xs).length = xs.length * 2 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    simp only [gf16ListLeBytes, List.flatMap_cons, List.length_append, leBytes16, List.length_cons,
      List.length_nil]
    change 2 + (gf16ListLeBytes rest).length = (rest.length + 1) * 2
    omega

/-- Little-endian byte serialization of `List Pt` (`4` B per element: `x: u16 @ +0, y: u16 @ +2`). -/
@[expose] def ptListLeBytes (pts : List Pt) : List (BitVec 8) :=
  pts.flatMap fun p => leBytes16 p.x.value ++ leBytes16 p.y.value

theorem ptListLeBytes_length (pts : List Pt) :
    (ptListLeBytes pts).length = pts.length * 4 := by
  induction pts with
  | nil => rfl
  | cons _ rest ih =>
    simp only [ptListLeBytes, List.flatMap_cons, List.length_append, leBytes16, List.length_cons,
      List.length_nil]
    change 4 + (ptListLeBytes rest).length = (rest.length + 1) * 4
    omega

/-- `spqr::encoding::polynomial::Poly` (`Vec<GF16>`, `24` B header, `elemSize = 2, align = 2`). -/
@[expose] def PolyOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (p : Poly) : SepProp :=
  SpqrFlatVecOwn block 2 2 ptr dq (gf16ListLeBytes p.coefficients)

/-- `spqr::encoding::polynomial::Point` (`Vec<GF16>`, `24` B header, `elemSize = 2, align = 2`). -/
@[expose] def PointOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (pt : Point) : SepProp :=
  SpqrFlatVecOwn block 2 2 ptr dq (gf16ListLeBytes pt.value)

/-- Contiguous slice of `Poly` headers (`24` B stride). -/
@[expose] def PolySliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) : List Poly → SepProp
  | [] => emp
  | p :: ps => PolyOwn block basePtr dq p ∗ PolySliceOwn block (basePtr + 24#64) dq ps

/-- Contiguous slice of `Point` headers (`24` B stride). -/
@[expose] def PointSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) : List Point → SepProp
  | [] => emp
  | p :: ps => PointOwn block basePtr dq p ∗ PointSliceOwn block (basePtr + 24#64) dq ps

/-- `spqr::encoding::polynomial::PolyEncoder` (`0x190 = 400` B at `ptr`, align `8`):
- `+0x00`: `EncoderState` discriminant (`0#32` = `.points`, `1#32` = `.polys`, `4` B pad `+0x04..+0x08`;
  niche `2#64` at `+0x00` represents `Result<PolyEncoder, EncodingError>::Err`),
- `+0x08..+0x188`: `16` `Vec<GF16>` headers (`384` B),
- `+0x188..+0x18c`: `idx : u32` (`4` B pad `+0x18c..+0x190`). -/
@[expose] def PolyEncoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (enc : PolyEncoder) : SepProp :=
  ∃ₛ pad0 pad1 : List (BitVec 8),
    ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧ pad1.length = 4⌝ ∗
    ptsTo (ptr + 4#64) dq pad0 ∗
    ptsToU32 (ptr + 0x188#64) dq enc.idx ∗
    ptsTo (ptr + 0x18c#64) dq pad1 ∗
    match enc.s with
    | .points pts =>
      ⌜pts.length = 16⌝ ∗
      ptsToU32 ptr dq 0#32 ∗
      PointSliceOwn block (ptr + 8#64) dq pts
    | .polys polys =>
      ⌜polys.length = 16⌝ ∗
      ptsToU32 ptr dq 1#32 ∗
      PolySliceOwn block (ptr + 8#64) dq polys

/-- `pqrpb::PolynomialEncoder` (`0x38 = 56` B at `ptr`, align `8`):
`pts: Vec<Vec<u8>>` at `+0x00..+0x18`, `polys: Vec<Vec<u8>>` at `+0x18..+0x30`,
`idx: u32` at `+0x30..+0x34`, `4` B padding at `+0x34..+0x38`. -/
@[expose] def ProtoPolyEncoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (pb : ProtoPolynomialEncoder) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    SpqrNestedByteVecOwn block ptr dq pb.pts ∗
    SpqrNestedByteVecOwn block (ptr + 0x18#64) dq pb.polys ∗
    ptsToU32 (ptr + 0x30#64) dq pb.idx ∗
    ptsTo (ptr + 0x34#64) dq pad

/-- `SortedSet<Pt>` (`Vec<Pt>`, `24` B header, `elemSize = 4, align = 2`). -/
@[expose] def SortedSetPtOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (s : SortedSetPt) : SepProp :=
  SpqrFlatVecOwn block 4 2 ptr dq (ptListLeBytes s.vec)

/-- Contiguous slice of `SortedSet<Pt>` headers (`24` B stride). -/
@[expose] def SortedSetSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) : List SortedSetPt → SepProp
  | [] => emp
  | s :: ss => SortedSetPtOwn block basePtr dq s ∗ SortedSetSliceOwn block (basePtr + 24#64) dq ss

/-- `spqr::encoding::polynomial::PolyDecoder` (`0x190 = 400` B at `ptr`, align `8`):
`pts: [SortedSet<Pt>; 16]` at `+0x00..+0x180`, `pts_needed: usize` at `+0x180..+0x188`,
`is_complete: bool` (`0#8` / `1#8`) at `+0x188` (`7` B pad `+0x189..+0x190`). -/
@[expose] def PolyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (dec : PolyDecoder) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ dec.pts.length = 16 ∧ dec.ptsNeeded < 2 ^ 64 ∧
      pad.length = 7⌝ ∗
    SortedSetSliceOwn block ptr dq dec.pts ∗
    ptsToU64 (ptr + 0x180#64) dq (BitVec.ofNat 64 dec.ptsNeeded) ∗
    ptsToU8 (ptr + 0x188#64) dq (if dec.isComplete then 1#8 else 0#8) ∗
    ptsTo (ptr + 0x189#64) dq pad

/-- `pqrpb::PolynomialDecoder` (`0x28 = 40` B at `ptr`, align `8`):
`pts: Vec<Vec<u8>>` at `+0x00..+0x18`, `pts_needed: u32` at `+0x18`, `polys: u32` at `+0x1c`,
`is_complete: bool` at `+0x20` (`7` B pad `+0x21..+0x28`). -/
@[expose] def ProtoPolyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (pb : ProtoPolynomialDecoder) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
    SpqrNestedByteVecOwn block ptr dq pb.pts ∗
    ptsToU32 (ptr + 0x18#64) dq pb.ptsNeeded ∗
    ptsToU32 (ptr + 0x1c#64) dq pb.polys ∗
    ptsToU8 (ptr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
    ptsTo (ptr + 0x21#64) dq pad

/-- `spqr::encoding::Chunk` (`0x22 = 34` B at `ptr`, align `2`):
`data: [u8; 32]` at `+0x00..+0x20`, `index: u16` at `+0x20..+0x22`. -/
@[expose] def ChunkOwn (ptr : BitVec 64) (dq : Dfrac) (c : Chunk) : SepProp :=
  ⌜ptr.toNat + 0x22 ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq c.data.toList ∗
  ptsToU16 (ptr + 0x20#64) dq c.index

/-! ## 5. Symmetric `Chain`, `VecDeque<ChainEpoch>`, `ChainPB`, & `VersionNegotiationPB` -/

/-- `spqr::chain::ChainEpochDirection` (`0x38 = 56` B at `ptr`, align `8`):
`next: Vec<u8>` at `+0x00..+0x18`, `prev: KeyHistory` (`Vec<u8>`, multiple of 36 B) at `+0x18..+0x30`,
`ctr: u32` at `+0x30` (`4` B pad `+0x34..+0x38`). -/
@[expose] def ChainEpochDirOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ced : ChainEpochDirection) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    SpqrByteVecOwn block ptr dq ced.next ∗
    SpqrByteVecOwn block (ptr + 0x18#64) dq ced.prev.data ∗
    ptsToU32 (ptr + 0x30#64) dq ced.ctr ∗
    ptsTo (ptr + 0x34#64) dq pad

/-- `pqrpb::chain::epoch::EpochDirection` (`0x38 = 56` B at `ptr`, align `8`). -/
@[expose] def EpochDirectionPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (pb : EpochDirectionPB) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    SpqrByteVecOwn block ptr dq pb.next ∗
    SpqrByteVecOwn block (ptr + 0x18#64) dq pb.prev ∗
    ptsToU32 (ptr + 0x30#64) dq pb.ctr ∗
    ptsTo (ptr + 0x34#64) dq pad

/-- `Option<pqrpb::chain::epoch::EpochDirection>` (`0x38 = 56` B; `None` has `vecNoneNicheWord` at `+0x00`). -/
@[expose] def OptEpochDirectionPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option EpochDirectionPB) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some pb => EpochDirectionPBOwn block ptr dq pb

/-- `spqr::chain::ChainEpoch` (`0x70 = 112` B at `ptr`, align `8`):
`send: ChainEpochDirection` at `+0x00..+0x38`, `recv: ChainEpochDirection` at `+0x38..+0x70`. -/
@[expose] def ChainEpochOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ep : ChainEpoch) : SepProp :=
  ⌜ptr.toNat + 0x70 ≤ 2 ^ 64⌝ ∗
  ChainEpochDirOwn block ptr dq ep.send ∗
  ChainEpochDirOwn block (ptr + 0x38#64) dq ep.recv

/-- `pqrpb::chain::Epoch` (`0x70 = 112` B at `ptr`, align `8`). -/
@[expose] def ChainEpochPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ep : ChainEpochPB) : SepProp :=
  ⌜ptr.toNat + 0x70 ≤ 2 ^ 64⌝ ∗
  OptEpochDirectionPBOwn block ptr dq ep.send ∗
  OptEpochDirectionPBOwn block (ptr + 0x38#64) dq ep.recv

/-- Contiguous slice of `ChainEpoch` elements (`0x70 = 112` B stride). -/
@[expose] def ChainEpochSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) : List ChainEpoch → SepProp
  | [] => emp
  | e :: es => ChainEpochOwn block basePtr dq e ∗ ChainEpochSliceOwn block (basePtr + 0x70#64) dq es

/-- Contiguous slice of `ChainEpochPB` elements (`0x70 = 112` B stride). -/
@[expose] def ChainEpochPBSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) : List ChainEpochPB → SepProp
  | [] => emp
  | e :: es =>
    ChainEpochPBOwn block basePtr dq e ∗ ChainEpochPBSliceOwn block (basePtr + 0x70#64) dq es

/-- `VecDeque<ChainEpoch>` (`0x20 = 32` B header at `hdrPtr`:
`[cap @ +0x00, ptr @ +0x08, head @ +0x10, len @ +0x18]`, element stride `0x70 = 112` B, align `8`).
Ring-buffer elements wrap at `cap`: when `head + links.length ≤ cap`, all `links` sit contiguously
at `[head .. head + links.length)` surrounded by two uninit segments; when `head + links.length > cap`,
the first `cap - head` elements sit at `[head .. cap)` and the remaining `links.length - (cap - head)`
sit at `[0 .. head + links.length - cap)`. -/
@[expose] def VecDequeChainEpochOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (links : List ChainEpoch) : SepProp :=
  ∃ₛ cap head : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
      links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
      (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
      bufPtr.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 0x10#64) dq (BitVec.ofNat 64 head) ∗
    ptsToU64 (hdrPtr + 0x18#64) dq (BitVec.ofNat 64 links.length) ∗
    (if cap = 0 then emp
     else
       (if head + links.length ≤ cap then
          ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) dq links ∗
          (if dq = .full then
             ptsToUninit bufPtr (head * 112) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + links.length) * 112))
               ((cap - (head + links.length)) * 112) ∗
             block bufPtr (cap * 112)
           else emp)
        else
          let firstLen := cap - head
          let wrapLen := links.length - firstLen
          ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) dq
            (links.take firstLen) ∗
          ChainEpochSliceOwn block bufPtr dq (links.drop firstLen) ∗
          (if dq = .full then
             ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
             block bufPtr (cap * 112)
           else emp)))

/-- `Option<pqrpb::ChainParams>` (`12` B = `0x0c` at `ptr`, align `4`:
`tag: u32` (`0` = `None`, `1` = `Some`) at `+0x00`, `max_jump: u32` at `+0x04`,
`max_ooo_keys: u32` at `+0x08`). -/
@[expose] def OptChainParamsPBOwn (ptr : BitVec 64) (dq : Dfrac)
    (opt : Option ChainParamsPB) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 12 ≤ 2 ^ 64 ∧ tail.length = 8⌝ ∗
      ptsToU32 ptr dq 0#32 ∗ ptsTo (ptr + 4#64) dq tail
  | some p =>
    ⌜ptr.toNat + 12 ≤ 2 ^ 64⌝ ∗
    ptsToU32 ptr dq 1#32 ∗
    ptsToU32 (ptr + 4#64) dq p.maxJump ∗
    ptsToU32 (ptr + 8#64) dq p.maxOooKeys

/-- `spqr::chain::Chain` (`0x58 = 88` B at `ptr`, align `8`):
- `+0x00..+0x20`: `links: VecDeque<ChainEpoch>`,
- `+0x20..+0x38`: `next_root: Vec<u8>`,
- `+0x38..+0x40`: `current_epoch: u64`,
- `+0x40..+0x48`: `send_epoch: u64`,
- `+0x48..+0x4c`: `params.max_jump: u32`, `+0x4c..+0x50`: `params.max_ooo_keys: u32`,
- `+0x50..+0x54`: `dir: Direction` (`0#32` = `.a2b`, `1#32` = `.b2a`, `4` B pad `+0x54..+0x58`). -/
@[expose] def ChainOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ch : Chain) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x58 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    VecDequeChainEpochOwn block ptr dq ch.links ∗
    SpqrByteVecOwn block (ptr + 0x20#64) dq ch.nextRoot ∗
    ptsToU64 (ptr + 0x38#64) dq ch.currentEpoch ∗
    ptsToU64 (ptr + 0x40#64) dq ch.sendEpoch ∗
    ptsToU32 (ptr + 0x48#64) dq ch.params.maxJump ∗
    ptsToU32 (ptr + 0x4c#64) dq ch.params.maxOooKeys ∗
    ptsToU32 (ptr + 0x50#64) dq ch.dir.toI32 ∗
    ptsTo (ptr + 0x54#64) dq pad

/-- `pqrpb::Chain` (`0x50 = 80` B at `ptr`, align `8`):
`links: Vec<ChainEpochPB>` at `+0x00..+0x18`, `next_root: Vec<u8>` at `+0x18..+0x30`,
`current_epoch: u64` at `+0x30`, `send_epoch: u64` at `+0x38`,
`params: Option<ChainParamsPB>` at `+0x40..+0x4c`, `direction: i32` at `+0x4c`. -/
@[expose] def ChainPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (pb : ChainPB) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜ptr.toNat + 0x50 ≤ 2 ^ 64 ∧
      pb.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
      bufPtr.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗
    ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (ptr + 8#64) dq bufPtr ∗
    ptsToU64 (ptr + 0x10#64) dq (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr dq pb.links ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112))
            ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    SpqrByteVecOwn block (ptr + 0x18#64) dq pb.nextRoot ∗
    ptsToU64 (ptr + 0x30#64) dq pb.currentEpoch ∗
    ptsToU64 (ptr + 0x38#64) dq pb.sendEpoch ∗
    OptChainParamsPBOwn (ptr + 0x40#64) dq pb.params ∗
    ptsToU32 (ptr + 0x4c#64) dq pb.direction

/-- `Option<pqrpb::Chain>` (`0x50 = 80` B; `None` has `vecNoneNicheWord` at `+0x00`). -/
@[expose] def OptChainPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option ChainPB) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x50 ≤ 2 ^ 64 ∧ tail.length = 72⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some pb => ChainPBOwn block ptr dq pb

/-- `pqrpb::pq_ratchet_state::VersionNegotiation` (`0x30 = 48` B at `ptr`, align `8`):
`auth_key: Vec<u8>` at `+0x00..+0x18`, `chain_params: Option<ChainParamsPB>` at `+0x18..+0x24`,
`direction: i32` at `+0x24`, `min_version: i32` at `+0x28` (`4` B pad `+0x2c..+0x30`). -/
@[expose] def VersionNegotiationPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (vn : VersionNegotiationPB) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    SpqrByteVecOwn block ptr dq vn.authKey ∗
    OptChainParamsPBOwn (ptr + 0x18#64) dq vn.chainParams ∗
    ptsToU32 (ptr + 0x24#64) dq vn.direction ∗
    ptsToU32 (ptr + 0x28#64) dq vn.minVersion ∗
    ptsTo (ptr + 0x2c#64) dq pad

/-- `Option<VersionNegotiation>` (`0x30 = 48` B; `None` has `vecNoneNicheWord` at `+0x00`). -/
@[expose] def OptVersionNegotiationPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option VersionNegotiationPB) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some vn => VersionNegotiationPBOwn block ptr dq vn

/-! ## 6. `spqr::Message`, `spqr::Params`, `spqr::Error`, and `Result` Envelopes -/

/-- `spqr::v1::chunked::states::Message` (`0x30 = 48` B at `ptr`, align `8`):
`epoch: u64` at `+0x00`, `payload` tag (`0..6`) at `+0x08`, `Chunk` (`34` B) at `+0x0a..+0x2c`
for chunk-carrying variants (with `1` B pad at `+0x09` and `4` B pad at `+0x2c..+0x30`). -/
@[expose] def MessageOwn (ptr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi) : SepProp :=
  ⌜ptr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗
  ptsToU64 ptr dq msg.epoch ∗
  match msg.payload with
  | .none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜tail.length = 39⌝ ∗ ptsToU8 (ptr + 8#64) dq 0#8 ∗ ptsTo (ptr + 9#64) dq tail
  | .hdr c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 1#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ek c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 2#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ekCt1Ack c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 3#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ct1Ack _ =>
    ∃ₛ tail : List (BitVec 8),
      ⌜tail.length = 39⌝ ∗ ptsToU8 (ptr + 8#64) dq 4#8 ∗ ptsTo (ptr + 9#64) dq tail
  | .ct1 c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 5#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ct2 c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 6#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1

/-- Borrowed `spqr::Params<'a>` (`0x28 = 40` B at `ptr`, align `8`) together with borrowed `authKey`
slice at `authKeyPtr`:
`auth_key: &[u8]` (`ptr @ +0x00, len @ +0x08`), `chain_params` (`max_jump @ +0x10, max_ooo_keys @ +0x14`),
`direction: u32 @ +0x18`, `version: u32 @ +0x1c`, `min_version: u32 @ +0x20` (`4` B pad `+0x24..+0x28`). -/
@[expose] def ParamsOwn (ptr authKeyPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (p : Params) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ pad.length = 4 ∧
      authKeyPtr ≠ 0#64 ∧ p.authKey.length < 2 ^ 63 ∧
      authKeyPtr.toNat + p.authKey.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 ptr dqParams authKeyPtr ∗
    ptsToU64 (ptr + 8#64) dqParams (BitVec.ofNat 64 p.authKey.length) ∗
    ptsToU32 (ptr + 0x10#64) dqParams p.chainParams.maxJump ∗
    ptsToU32 (ptr + 0x14#64) dqParams p.chainParams.maxOooKeys ∗
    ptsToU32 (ptr + 0x18#64) dqParams p.direction.toI32 ∗
    ptsToU32 (ptr + 0x1c#64) dqParams p.version.toI32 ∗
    ptsToU32 (ptr + 0x20#64) dqParams p.minVersion.toI32 ∗
    ptsTo (ptr + 0x24#64) dqParams pad ∗
    ptsTo authKeyPtr dqKey p.authKey

/-- Variant discriminant byte (`0..15`) of `spqr::Error` at `+0x00` (verified from `Error::fmt`). -/
@[expose] def spqrErrorTag : Error → BitVec 8
  | .stateDecode => 0#8
  | .notImplemented => 1#8
  | .msgDecode => 2#8
  | .macVerifyFailed => 3#8
  | .epochOutOfRange _ => 4#8
  | .encodingDecoding => 5#8
  | .serialization => 6#8
  | .versionMismatch => 7#8
  | .minimumVersion => 8#8
  | .keyJump _ _ => 9#8
  | .keyTrimmed _ => 10#8
  | .keyAlreadyRequested _ => 11#8
  | .erroneousDataReceived => 12#8
  | .sendKeyEpochDecreased _ _ => 13#8
  | .invalidParams _ => 14#8
  | .chainNotAvailable => 15#8

/-- Pure payload compatibility predicate on a `24`-byte (`0x18` B, align `8`) `spqr::Error` buffer
`bs` (`bs.length = 24`) matching `CryptoVerification.LibsignalSpqrV1.Error`. -/
@[expose] def SpqrErrorBytesMatch (bs : List (BitVec 8)) (err : Error) : Prop :=
  bs.length = 24 ∧ bs[0]? = some (spqrErrorTag err) ∧
  match err with
  | .epochOutOfRange ep => bs.extract 8 16 = leBytes64 ep
  | .keyJump ctr atIdx =>
    bs.extract 4 8 = leBytes32 ctr ∧ bs.extract 8 12 = leBytes32 atIdx
  | .keyTrimmed atIdx => bs.extract 4 8 = leBytes32 atIdx
  | .keyAlreadyRequested atIdx => bs.extract 4 8 = leBytes32 atIdx
  | .sendKeyEpochDecreased sendEp ep =>
    bs.extract 8 16 = leBytes64 sendEp ∧ bs.extract 16 24 = leBytes64 ep
  | .encodingDecoding => ∃ sub : BitVec 8, sub.toNat ≤ 3 ∧ bs[1]? = some sub
  | .serialization => ∃ sub : BitVec 8, sub.toNat ≤ 1 ∧ bs[1]? = some sub
  | _ => True

/-- `spqr::Error` (`0x18 = 24` B at `ptr`, align `8`). For `.invalidParams`, also carries persistent
read access to the `&'static str` payload at `(+0x08, +0x10)`. -/
@[expose] def SpqrErrorOwn (ptr : BitVec 64) (dq : Dfrac) (err : Error) : SepProp :=
  ∃ₛ bs : List (BitVec 8),
    ⌜ptr.toNat + 0x18 ≤ 2 ^ 64 ∧ SpqrErrorBytesMatch bs err⌝ ∗
    ptsTo ptr dq bs ∗
    match err with
    | .invalidParams msg =>
      ∃ₛ sPtr : BitVec 64,
        let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
        ⌜bs.extract 8 16 = leBytes64 sPtr ∧
          bs.extract 16 24 = leBytes64 (BitVec.ofNat 64 msgBytes.length) ∧
          sPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗
        ptsTo sPtr .discarded msgBytes
    | _ => emp

/-- Niche-encoded `Result<Chain, spqr::Error>` (`0x58 = 88` B at `sretPtr`, align `8`):
`Ok(ch)` stores `ch : Chain` directly (`links.cap < 2^63` ≠ `-1`);
`Err(err)` stores `vecNoneNicheWord` (`-1`) at `+0x00` and `err : spqr::Error` (`24` B) at `+0x08..+0x20`
with `56` trailing uninit/padding bytes at `+0x20..+0x58`. -/
@[expose] def ChainResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : Except Error Chain) : SepProp :=
  match res with
  | .ok ch => ChainOwn block sretPtr dq ch
  | .error err =>
    ∃ₛ tail : List (BitVec 8),
      ⌜sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ tail.length = 56⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SpqrErrorOwn (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x20#64) dq tail

/-- Tagged `Result<Vec<u8>, spqr::Error>` (`0x20 = 32` B at `sretPtr`, align `8`; returned by
`spqr::initial_state`):
- `Ok(vec)`: `[sretPtr + 0x00] = 0#64`, `vec : Vec<u8>` at `+0x08..+0x20`,
- `Err(err)`: `[sretPtr + 0x00] = 1#64`, `err : spqr::Error` at `+0x08..+0x20`. -/
@[expose] def ByteVecResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : Except Error (List (BitVec 8))) : SepProp :=
  match res with
  | .ok bs =>
    ⌜sretPtr.toNat + 0x20 ≤ 2 ^ 64⌝ ∗
    ptsToU64 sretPtr dq 0#64 ∗
    SpqrByteVecOwn block (sretPtr + 8#64) dq bs
  | .error err =>
    ⌜sretPtr.toNat + 0x20 ≤ 2 ^ 64⌝ ∗
    ptsToU64 sretPtr dq 1#64 ∗
    SpqrErrorOwn (sretPtr + 8#64) dq err

/-! ## 7. Shared `Reaches` Framing Helpers -/

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post)
    (hperm : rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) h

theorem reaches_forget_ptsTo_4th {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C rest : SepProp} (addr : BitVec 64) {bs : List (BitVec 8)} (len : Nat)
    {post : BitVec 64 → SepProp}
    (hlen : bs.length = len)
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ ptsToUninit addr len ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ptsTo addr .full bs ∗ rest) post := by
  subst hlen
  refine Reaches.bupd_left (Q := A ∗ B ∗ C ∗ ptsToUninit addr bs.length ∗ rest) ?_ hk
  exact Entails.trans
    (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C
      (Entails.trans (AtomSep.sepConj_mono_left rest (ptsTo_uninit_of_full addr bs))
        (bupd_frame_r _ rest)))))
    (Entails.trans (sepConj_mono_right A (sepConj_mono_right B (bupd_frame_l C _)))
      (Entails.trans (sepConj_mono_right A (bupd_frame_l B _)) (bupd_frame_l A _)))

end LibsignalBinary.Proofs.Spqr.Defs
