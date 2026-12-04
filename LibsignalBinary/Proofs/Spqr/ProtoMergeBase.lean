/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# Shared SPQR v1.6.0 `prost::encoding::message::merge` Proof Infrastructure (`ProtoMergeBase`)

Shared code/data atom abbreviations, `ChainParamsPBOwn` adapter, suffix-tracking slice cursor
lemmas (`ProstSubCursorOwn`), `decodeKey` bit-twiddling lemmas, `ProstDecodeErrOwn` envelope
combinators, `Vec<Vec<u8>>` relocation/append helpers, and linear `O(bs.length)` heap-budget
accounting for `ProtoMerge*` and `ProtoDecodeState` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  pers_dup affine_elim sepConj_assoc sepConj_comm emp_sepConj sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsTo_nil length_leBytes64
)
open Carbon.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice)
open VerifiedLibraries.Mallocng (freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ProtoAuthenticator PolynomialEncoder
  PolynomialDecoder EpochDirectionPB V1State PqRatchetState pbToProtoPolyEncoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr MIN_TAG RECURSION_LIMIT
  decodeVarintAux decodeVarint decodeKey dropExact takeExact skipFieldNonGroup skipGroupLoop
  skipFieldAux skipField checkWireType mergeUint32 mergeUint64 mergeInt32 mergeBool
  mergeBytes mergeRepeatedBytes mergeFieldsLoop mergeMessage mergeOptMessage mergeRepeatedMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep decodeVarint_length_lt
  decodeKey_length_lt takeExact_eq_take_drop dropExact_eq_drop mergeLoopBin mergeMessageBin
  mergeMessageBin_eq_proto_mergeMessage)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry ProstStackBufOwn ProstDecodeErrorInnerOwn
  prostRawVecGrowOneCap prostGrowPhysAfter prostGrowSlotsAfter ProstGrowBudgetOk prostPushCapAfter
  prostPushPhysAfter prostPushSlotsAfter ProstPushBudgetOk prostDecodeErrorFromSpec
  prostDecodeErrorPushSpec)
open LibsignalBinary.Proofs.Spqr.Defs (extRustDeallocSym extGrowOneVecU8Sym
  extProstDecodeErrorFromSym extProstDecodeErrorPushSym SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstKindNonOwning
  ProstDecodeErrOwn prostDecodeVarintSpec prostSkipFieldSpec prostBytesMergeSpec prostMessageMergeSpec)
open LibsignalBinary.Generated.Spqr (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtom rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs9vWyNfiRYgx_4spqrAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs9vWyNfiRYgx_4spqrAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet11ChainParamsQRShEBTAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet13AuthenticatorQRShEBTAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialDecoderQRShEBTAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderQRShEBTAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet7V1StateQRShEBTAtom spqr_rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet7V1StateQRShEBTAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5chain5epoch14EpochDirectionQRShEBXAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked10Ct1SampledQRShEBXAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked10Ct2SampledQRShEBXAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked10HeaderSentQRShEBXAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked11Ct1ReceivedQRShEBXAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked11KeysSampledQRShEBXAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked13KeysUnsampledQRShEBXAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked14HeaderReceivedQRShEBXAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked15Ct1AcknowledgedQRShEBXAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked16NoHeaderReceivedQRShEBXAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked17EkSentCt1ReceivedQRShEBXAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked20EkReceivedCt1SampledQRShEBXAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17EkSentCt1ReceivedQRShEBXAtom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked7Ct1SentQRShEBXAtom rNvCs9vWyNfiRYgx_4spqr12decode_stateAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6option6OptionNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state10InnerStateEEB14Atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet14PqRatchetStateEBGAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked10HeaderSentEBKAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked11Ct1ReceivedEBKAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked14HeaderReceivedEBKAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked16NoHeaderReceivedEBKAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked17EkSentCt1ReceivedEBKAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17Ct1SentEkReceivedEBKAtom)

/-! ## 1. `SpqrAtoms` Abbreviations & `ChainParamsPBOwn` -/

abbrev decodeVarintAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtom
abbrev skipFieldAtom := rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs9vWyNfiRYgx_4spqrAtom
abbrev bytesMergeAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs9vWyNfiRYgx_4spqrAtom
abbrev mergeChainParamsAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet11ChainParamsQRShEBTAtom
abbrev mergeAuthenticatorAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet13AuthenticatorQRShEBTAtom
abbrev mergePolyDecoderAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialDecoderQRShEBTAtom
abbrev mergePolyEncoderAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderQRShEBTAtom
abbrev mergeV1StateAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet7V1StateQRShEBTAtom
abbrev mergeV1StateJtAtom := spqr_rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet7V1StateQRShEBTAtom
abbrev mergeEpochDirectionAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5chain5epoch14EpochDirectionQRShEBXAtom
abbrev mergeChunkedCt1SampledAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked10Ct1SampledQRShEBXAtom
abbrev mergeChunkedCt2SampledAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked10Ct2SampledQRShEBXAtom
abbrev mergeChunkedHeaderSentAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked10HeaderSentQRShEBXAtom
abbrev mergeChunkedCt1ReceivedAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked11Ct1ReceivedQRShEBXAtom
abbrev mergeChunkedKeysSampledAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked11KeysSampledQRShEBXAtom
abbrev mergeChunkedKeysUnsampledAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked13KeysUnsampledQRShEBXAtom
abbrev mergeChunkedHeaderReceivedAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked14HeaderReceivedQRShEBXAtom
abbrev mergeChunkedCt1AcknowledgedAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked15Ct1AcknowledgedQRShEBXAtom
abbrev mergeChunkedNoHeaderReceivedAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked16NoHeaderReceivedQRShEBXAtom
abbrev mergeChunkedEkSentCt1ReceivedAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked17EkSentCt1ReceivedQRShEBXAtom
abbrev mergeChunkedEkRecvCt1SampledAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked20EkReceivedCt1SampledQRShEBXAtom
abbrev mergeUnchunkedEkSentCt1ReceivedAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17EkSentCt1ReceivedQRShEBXAtom
abbrev mergeUnchunkedCt1SentAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked7Ct1SentQRShEBXAtom
abbrev spqrDecodeStateAtom := rNvCs9vWyNfiRYgx_4spqr12decode_stateAtom
abbrev dropOptInnerStateAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6option6OptionNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state10InnerStateEEB14Atom
abbrev dropPqRatchetStateAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet14PqRatchetStateEBGAtom
abbrev dropPolyEncoderPbAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtom
abbrev dropChunkedHeaderSentPbAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked10HeaderSentEBKAtom
abbrev dropChunkedCt1ReceivedPbAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked11Ct1ReceivedEBKAtom
abbrev dropChunkedHeaderReceivedPbAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked14HeaderReceivedEBKAtom
abbrev dropChunkedNoHeaderReceivedPbAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked16NoHeaderReceivedEBKAtom
abbrev dropChunkedEkSentCt1ReceivedPbAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked17EkSentCt1ReceivedEBKAtom
abbrev dropUnchunkedCt1SentEkReceivedPbAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17Ct1SentEkReceivedEBKAtom

/-- `pqrpb::ChainParams` (`8` B at `ptr`, align `4`: `max_jump @ +0x00`, `max_ooo_keys @ +0x04`). -/
@[expose] def ChainParamsPBOwn (_block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (p : ChainParamsPB) : SepProp := ⌜ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU32 ptr dq p.maxJump ∗ ptsToU32 (ptr + 4#64) dq p.maxOooKeys

/-! ## 2. Pure Suffix-Preservation & `decodeKey` Bit-Manipulation Lemmas -/

theorem decodeVarintAux_suffix :
    ∀ (fuel idx : Nat) (acc : BitVec 64) (bs : List (BitVec 8)) (v : BitVec 64) (bs' : List (BitVec 8)),
      decodeVarintAux fuel idx acc bs = .ok (v, bs') → bs'.length < bs.length ∧ bs' = bs.drop (bs.length - bs'.length)
  | 0, _, _, _, _, _, h => nomatch h
  | _ + 1, _, _, [], _, _, h => nomatch h
  | fuel + 1, idx, acc, b :: rest, v, bs', h => by
    simp only [decodeVarintAux] at h
    by_cases h9 : idx == 9
    · simp only [h9, ↓reduceIte] at h
      by_cases hb : b ≥ 0x02#8
      · simp [hb] at h
      · simp only [hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        exact ⟨by simp, by rw [show (b :: rest).length - rest.length = 1 by simp]; rfl⟩
    · simp only [h9, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : b < 0x80#8
      · simp only [hlt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        exact ⟨by simp, by rw [show (b :: rest).length - rest.length = 1 by simp]; rfl⟩
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨hlt_r, hdrop_r⟩ := decodeVarintAux_suffix fuel (idx + 1) _ rest v bs' h
        refine ⟨by simp; omega, ?_⟩
        rw [show (b :: rest).length - bs'.length = (rest.length - bs'.length) + 1 by simp; omega,
            List.drop_succ_cons, ← hdrop_r]

theorem decodeVarint_suffix {bs bs' : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint bs = .ok (v, bs')) :
    bs'.length < bs.length ∧ bs' = bs.drop (bs.length - bs'.length) :=
  decodeVarintAux_suffix 10 0 0#64 bs v bs' h

theorem drop_compose {bs r1 r2 : List (BitVec 8)}
    (hle1 : r1.length ≤ bs.length) (hd1 : r1 = bs.drop (bs.length - r1.length))
    (hle2 : r2.length ≤ r1.length) (hd2 : r2 = r1.drop (r1.length - r2.length)) :
    r2.length ≤ bs.length ∧ r2 = bs.drop (bs.length - r2.length) :=
  ⟨Nat.le_trans hle2 hle1, Eq.trans hd2 (Eq.trans (congrArg (List.drop (r1.length - r2.length)) hd1)
    (by rw [List.drop_drop]; congr 1; omega))⟩

theorem decodeKey_suffix {bs bs' : List (BitVec 8)} {tag : BitVec 32} {wt : WireType}
    (h : decodeKey bs = .ok ((tag, wt), bs')) :
    bs'.length < bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  unfold decodeKey at h
  rcases hdv : decodeVarint bs with _ | ⟨key, rest⟩
  · simp [hdv, Bind.bind, Except.bind] at h
  · simp only [hdv, Bind.bind, Except.bind] at h
    by_cases hk : key > 0xffffffff#64
    · simp [hk] at h
    · simp only [hk, ↓reduceIte] at h
      rcases hw : WireType.ofU64? (key &&& 0x7#64) with _ | w
      · simp [hw] at h
      · simp only [hw] at h
        by_cases ht : (key >>> 3).truncate 32 < MIN_TAG
        · simp [ht] at h
        · simp only [ht, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact decodeVarint_suffix hdv

theorem dropExact_suffix {n : Nat} {bs bs' : List (BitVec 8)} (h : dropExact n bs = .ok bs') :
    bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  rw [dropExact_eq_drop] at h
  by_cases hle : n ≤ bs.length
  · simp only [hle, ↓reduceIte, Except.ok.injEq] at h; subst h
    exact ⟨by rw [List.length_drop]; omega, by rw [List.length_drop, Nat.sub_sub_self hle]⟩
  · simp only [hle, ↓reduceIte] at h; nomatch h

theorem skipFieldNonGroup_suffix {wt : WireType} {bs bs' : List (BitVec 8)}
    (h : skipFieldNonGroup wt bs = .ok bs') :
    bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  cases wt with
  | varint =>
    simp only [skipFieldNonGroup, Bind.bind, Except.bind] at h
    rcases hdv : decodeVarint bs with _ | ⟨_, rest⟩ <;> simp [hdv] at h
    subst h; have ⟨hlt, hd⟩ := decodeVarint_suffix hdv; exact ⟨Nat.le_of_lt hlt, hd⟩
  | ThirtyTwoBit | SixtyFourBit => exact dropExact_suffix h
  | lengthDelimited =>
    simp only [skipFieldNonGroup, Bind.bind, Except.bind] at h
    rcases hdv : decodeVarint bs with _ | ⟨_, rest⟩ <;> simp [hdv] at h
    have ⟨hlt1, hd1⟩ := decodeVarint_suffix hdv
    have ⟨hle2, hd2⟩ := dropExact_suffix h
    exact drop_compose (Nat.le_of_lt hlt1) hd1 hle2 hd2
  | startGroup | endGroup => simp [skipFieldNonGroup] at h

theorem skipGroupLoop_suffix {skipOne : WireType → BitVec 32 → List (BitVec 8) →
    Except DecodeErr (List (BitVec 8))}
    (hskip : ∀ w t b b', skipOne w t b = .ok b' →
      b'.length ≤ b.length ∧ b' = b.drop (b.length - b'.length)) :
    ∀ (fuel : Nat) (tag : BitVec 32) (bs bs' : List (BitVec 8)),
      skipGroupLoop skipOne fuel tag bs = .ok bs' →
      bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length)
  | 0, _, _, _, h => nomatch h
  | fuel + 1, tag, bs, bs', h => by
    simp only [skipGroupLoop, Bind.bind, Except.bind] at h
    rcases hdk : decodeKey bs with _ | ⟨⟨t', wt'⟩, rest⟩
    · simp [hdk] at h
    · simp only [hdk] at h
      have ⟨hlt1, hd1⟩ := decodeKey_suffix hdk
      rcases heend : (wt' == .endGroup) with _ | _
      · simp only [heend, Bool.false_eq_true, ↓reduceIte] at h
        rcases hs1 : skipOne wt' t' rest with _ | rest'
        · simp [hs1] at h
        · simp only [hs1] at h
          have ⟨hle2, hd2⟩ := hskip wt' t' rest rest' hs1
          have ⟨hle12, hd12⟩ := drop_compose (Nat.le_of_lt hlt1) hd1 hle2 hd2
          have ⟨hle3, hd3⟩ := skipGroupLoop_suffix hskip fuel tag rest' bs' h
          exact drop_compose hle12 hd12 hle3 hd3
      · simp only [heend, ↓reduceIte] at h
        rcases hteq : (t' != tag) with _ | _
        · simp only [hteq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
          subst h; exact ⟨Nat.le_of_lt hlt1, hd1⟩
        · simp only [hteq, ↓reduceIte] at h; nomatch h

theorem skipFieldAux_suffix :
    ∀ (d : Nat) (wt : WireType) (tag : BitVec 32) (bs bs' : List (BitVec 8)),
      skipFieldAux d wt tag bs = .ok bs' →
      bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length)
  | 0, _, _, _, _, h => nomatch h
  | d + 1, wt, tag, bs, bs', h => by
    simp only [skipFieldAux] at h
    by_cases hg : wt == .startGroup
    · simp only [hg, ↓reduceIte] at h
      exact skipGroupLoop_suffix (skipFieldAux_suffix d) bs.length tag bs bs' h
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h; exact skipFieldNonGroup_suffix h

theorem skipField_suffix {wt : WireType} {tag : BitVec 32} {bs bs' : List (BitVec 8)} {d : Nat}
    (h : skipField wt tag bs d = .ok bs') :
    bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length) :=
  skipFieldAux_suffix d wt tag bs bs' h

theorem mergeBytes_suffix {wt : WireType} {bs bs' v : List (BitVec 8)}
    (h : mergeBytes wt bs = .ok (v, bs')) :
    bs'.length < bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  unfold mergeBytes checkWireType at h
  by_cases hwt : .lengthDelimited != wt
  · simp [hwt, Bind.bind, Except.bind] at h
  · simp only [hwt, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at h
    rcases hdv : decodeVarint bs with _ | ⟨len, rest⟩ <;> simp [hdv] at h
    rw [takeExact_eq_take_drop] at h
    by_cases hle : len.toNat ≤ rest.length
    · simp only [hle, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have ⟨hlt1, hd1⟩ := decodeVarint_suffix hdv
      have hld : (rest.drop len.toNat).length = rest.length - len.toNat := List.length_drop
      have hd2 : rest.drop len.toNat = rest.drop (rest.length - (rest.drop len.toNat).length) := by
        rw [hld, Nat.sub_sub_self hle]
      have ⟨_, hd12⟩ := drop_compose (Nat.le_of_lt hlt1) hd1 (by rw [hld]; omega) hd2
      exact ⟨by omega, hd12⟩
    · simp only [hle, ↓reduceIte] at h; nomatch h

theorem mergeMessage_suffix {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat →
      Except DecodeErr (M × List (BitVec 8))}
    {wt : WireType} {m m' : M} {bs bs' : List (BitVec 8)} {d : Nat}
    (h : mergeMessage mf wt m bs d = .ok (m', bs')) :
    bs'.length < bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  unfold mergeMessage checkWireType at h
  by_cases hwt : .lengthDelimited != wt
  · simp [hwt, Bind.bind, Except.bind] at h
  · simp only [hwt, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at h
    cases d with
    | zero => simp at h
    | succ d' =>
      dsimp only at h
      rcases hdv : decodeVarint bs with _ | ⟨len, rest⟩ <;> simp [hdv] at h
      rw [takeExact_eq_take_drop] at h
      by_cases hle : len.toNat ≤ rest.length
      · simp only [hle, ↓reduceIte] at h
        rcases hloop : mergeFieldsLoop mf (rest.take len.toNat).length m (rest.take len.toNat) d'
          with _ | m2
        · rw [hloop] at h; nomatch h
        · rw [hloop] at h; injection h with hp; injection hp with _ hr; subst hr
          have ⟨hlt1, hd1⟩ := decodeVarint_suffix hdv
          have hld : (rest.drop len.toNat).length = rest.length - len.toNat := List.length_drop
          have hd2 : rest.drop len.toNat =
              rest.drop (rest.length - (rest.drop len.toNat).length) := by
            rw [hld, Nat.sub_sub_self hle]
          have ⟨_, hd12⟩ := drop_compose (Nat.le_of_lt hlt1) hd1 (by rw [hld]; omega) hd2
          exact ⟨by omega, hd12⟩
      · simp only [hle, ↓reduceIte] at h; nomatch h

theorem wt_reg_eq_two_iff {x0 : BitVec 64} {wt : WireType}
    (hx0 : x0.truncate 8 = wt.toU32.truncate 8) :
    ((x0 &&& 0xff#64) == 2#64) = true ↔ wt = .lengthDelimited := by
  have h8 : x0 &&& 0xff#64 = (x0.truncate 8).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have hmod : x0.toNat &&& 255 = x0.toNat % 256 := Nat.and_two_pow_sub_one_eq_mod x0.toNat 8
    rw [hmod]; omega
  rw [h8, hx0]; cases wt <;> decide

theorem wireType_of_low3 {key : BitVec 64} (hlt : (key &&& 0x7#64).toNat < 6) :
    ∃ wt : WireType,
      WireType.ofU64? (key &&& 0x7#64) = some wt ∧
      wt.toU32.truncate 8 = (key &&& 0x7#64).truncate 8 ∧
      (((key &&& 0x7#64) == 0#64) = true ↔ wt = .varint) ∧
      (((key &&& 0x7#64) == 2#64) = true ↔ wt = .lengthDelimited) := by
  have hval : key &&& 0x7#64 = BitVec.ofNat 64 (key &&& 0x7#64).toNat := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; have := (key &&& 0x7#64).isLt; omega
  rcases (show (key &&& 0x7#64).toNat = 0 ∨ (key &&& 0x7#64).toNat = 1 ∨
      (key &&& 0x7#64).toNat = 2 ∨ (key &&& 0x7#64).toNat = 3 ∨
      (key &&& 0x7#64).toNat = 4 ∨ (key &&& 0x7#64).toNat = 5 by omega) with
    h0 | h1 | h2 | h3 | h4 | h5
  · rw [h0] at hval; rw [hval]; exact ⟨.varint, by decide⟩
  · rw [h1] at hval; rw [hval]; exact ⟨.SixtyFourBit, by decide⟩
  · rw [h2] at hval; rw [hval]; exact ⟨.lengthDelimited, by decide⟩
  · rw [h3] at hval; rw [hval]; exact ⟨.startGroup, by decide⟩
  · rw [h4] at hval; rw [hval]; exact ⟨.endGroup, by decide⟩
  · rw [h5] at hval; rw [hval]; exact ⟨.ThirtyTwoBit, by decide⟩

theorem decodeKey_err_of_hi32 {bs rest : List (BitVec 8)} {key : BitVec 64}
    (hdv : decodeVarint bs = .ok (key, rest)) (hhi : key >>> 32 ≠ 0#64) :
    (decodeKey bs).toOption = none := by
  have hgt : key > 0xffffffff#64 := by bv_omega
  simp [decodeKey, hdv, hgt, Bind.bind, Except.bind, Except.toOption]

theorem decodeKey_err_of_wt_ge6 {bs rest : List (BitVec 8)} {key : BitVec 64}
    (hdv : decodeVarint bs = .ok (key, rest))
    (hhi : key >>> 32 = 0#64) (hwt : ¬ (key &&& 0x7#64).toNat < 6) :
    (decodeKey bs).toOption = none := by
  have hle : ¬ (key > 0xffffffff#64) := by bv_omega
  have hbnd : (key &&& 0x7#64).toNat < 8 := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have hmod : key.toNat &&& 7 = key.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod key.toNat 3
    rw [hmod]; omega
  have hv : key &&& 0x7#64 = BitVec.ofNat 64 (key &&& 0x7#64).toNat := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  rcases (show (key &&& 0x7#64).toNat = 6 ∨ (key &&& 0x7#64).toNat = 7 by omega) with h6 | h7
  · rw [h6] at hv; simp [decodeKey, hdv, hle, hv, WireType.ofU64?, Bind.bind, Except.bind, Except.toOption]
  · rw [h7] at hv; simp [decodeKey, hdv, hle, hv, WireType.ofU64?, Bind.bind, Except.bind, Except.toOption]

theorem decodeKey_err_of_zero_tag {bs rest : List (BitVec 8)} {key : BitVec 64}
    (hdv : decodeVarint bs = .ok (key, rest))
    (hhi : key >>> 32 = 0#64) (hwt : (key &&& 0x7#64).toNat < 6)
    (htag : (key.truncate 32) >>> 3 = 0#32) :
    (decodeKey bs).toOption = none := by
  have hle : ¬ (key > 0xffffffff#64) := by bv_omega
  obtain ⟨wt, hof, _, _, _⟩ := wireType_of_low3 hwt
  have hsh : (key >>> 3).truncate 32 = (key.truncate 32) >>> 3 := by bv_omega
  have hlt_min : (key >>> 3).truncate 32 < MIN_TAG := by rw [hsh, htag]; decide
  simp [decodeKey, hdv, hle, hof, hlt_min, Bind.bind, Except.bind, Except.toOption]

theorem decodeKey_ok_of_checks {bs rest : List (BitVec 8)} {key : BitVec 64}
    (hdv : decodeVarint bs = .ok (key, rest))
    (hhi : key >>> 32 = 0#64) (hwt : (key &&& 0x7#64).toNat < 6)
    (htag : (key.truncate 32) >>> 3 ≠ 0#32) :
    ∃ wt : WireType,
      wt.toU32.truncate 8 = (key &&& 0x7#64).truncate 8 ∧
      (((key &&& 0x7#64) == 0#64) = true ↔ wt = .varint) ∧
      (((key &&& 0x7#64) == 2#64) = true ↔ wt = .lengthDelimited) ∧
      decodeKey bs = .ok (((key.truncate 32) >>> 3, wt), rest) := by
  have hle : ¬ (key > 0xffffffff#64) := by bv_omega
  obtain ⟨wt, hof, htr, hv, hld⟩ := wireType_of_low3 hwt
  have hsh : (key >>> 3).truncate 32 = (key.truncate 32) >>> 3 := by bv_omega
  have hge_min : ¬ ((key.truncate 32) >>> 3 < MIN_TAG) := by unfold MIN_TAG; bv_omega
  refine ⟨wt, htr, hv, hld, ?_⟩
  simp [decodeKey, hdv, hle, hof, hsh, hge_min, Bind.bind, Except.bind]

/-! ## 3. Suffix-Tracking Cursor (`ProstSubCursorOwn`) & `ptsTo` Splitting -/

@[expose] def ProstSubCursorOwn (bufPtrPtr slicePtr basePtr : BitVec 64)
    (baseBs cur : List (BitVec 8)) : SepProp :=
  ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧
    cur = baseBs.drop (baseBs.length - cur.length)⌝ ∗
  ProstBufCursorOwn bufPtrPtr slicePtr
    (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)) cur

theorem prostSubCursorOwn_init (bufPtrPtr slicePtr basePtr : BitVec 64)
    (baseBs : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr basePtr baseBs ⊢
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs baseBs := by
  unfold ProstBufCursorOwn ProstSubCursorOwn
  apply pure_sepConj_elim_left; rintro ⟨hb1, hb2, hb3⟩
  have hp : baseBs.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧
      baseBs = baseBs.drop (baseBs.length - baseBs.length) := ⟨Nat.le_refl _, hb3, by simp⟩
  rw [show basePtr + BitVec.ofNat 64 (baseBs.length - baseBs.length) = basePtr by simp]
  exact pure_sepConj_intro_left hp (pure_sepConj_intro_left ⟨hb1, hb2, hb3⟩ Entails.rfl)

theorem prostSubCursorOwn_split (bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (baseBs cur : List (BitVec 8)) :
    (ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs) ⊢
      let k := baseBs.length - cur.length
      (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝ ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 k) cur ∗
        ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗
        ptsTo basePtr dq (baseBs.take k)) := by
  dsimp only [ProstSubCursorOwn, ProstBufCursorOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧
      cur = baseBs.drop (baseBs.length - cur.length)⌝ ∗
    (⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64⌝ ∗
     (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToU64 slicePtr .full (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)) ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗
      ptsTo basePtr dq baseBs))) ?_
  apply pure_sepConj_elim_left; rintro ⟨hle, hbase_bnd, hcur⟩
  apply pure_sepConj_elim_left; rintro ⟨hb1, hb2, hcur_bnd⟩
  have hk_len : (baseBs.take (baseBs.length - cur.length)).length = baseBs.length - cur.length :=
    List.length_take_of_le (by omega)
  have hcat : baseBs = baseBs.take (baseBs.length - cur.length) ++ cur := by
    conv_lhs => rw [← List.take_append_drop (baseBs.length - cur.length) baseBs, ← hcur]
  have hpts : ptsTo basePtr dq baseBs =
      (ptsTo basePtr dq (baseBs.take (baseBs.length - cur.length)) ∗
       ptsTo (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)) dq cur) := by
    conv_lhs => rw [hcat]
    rw [ptsTo_append (addr := basePtr) (dq := dq)
      (bs1 := baseBs.take (baseBs.length - cur.length)) (bs2 := cur) (by rw [hk_len]; omega), hk_len]
  rw [hpts]; refine pure_sepConj_intro_left ⟨hle, hbase_bnd, hcur⟩ ?_
  refine Entails.trans ?_
    (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hb1, hb2, hcur_bnd⟩ Entails.rfl))
  sep_perm

theorem prostSubCursorOwn_advance (bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (baseBs cur cur' : List (BitVec 8))
    (hle1 : cur.length ≤ baseBs.length) (hbase_bnd : basePtr.toNat + baseBs.length ≤ 2 ^ 64)
    (hcur1 : cur = baseBs.drop (baseBs.length - cur.length))
    (hle2 : cur'.length ≤ cur.length) (hcur2 : cur' = cur.drop (cur.length - cur'.length)) :
    let k := baseBs.length - cur.length
    (ProstBufCursorOwn bufPtrPtr slicePtr
        ((basePtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (cur.length - cur'.length)) cur' ∗
      ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ⊢
      (ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs) := by
  intro k
  have ⟨hle12, hcur12⟩ := drop_compose hle1 hcur1 hle2 hcur2
  have hptr_eq : (basePtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (cur.length - cur'.length) =
      basePtr + BitVec.ofNat 64 (baseBs.length - cur'.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show k + (cur.length - cur'.length) =
      baseBs.length - cur'.length by omega]
  have hk_len : (baseBs.take k).length = k := List.length_take_of_le (by omega)
  have hcat : baseBs = baseBs.take k ++ cur := by
    conv_lhs => rw [← List.take_append_drop k baseBs, ← hcur1]
  have hpts : (ptsTo basePtr dq (baseBs.take k) ∗ ptsTo (basePtr + BitVec.ofNat 64 k) dq cur) =
      ptsTo basePtr dq baseBs := by
    conv_rhs => rw [hcat]
    rw [ptsTo_append (addr := basePtr) (dq := dq) (bs1 := baseBs.take k) (bs2 := cur)
      (by rw [hk_len]; omega), hk_len]
  rw [hptr_eq, sepConj_comm (ptsTo (basePtr + BitVec.ofNat 64 k) dq cur), hpts]
  unfold ProstSubCursorOwn
  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hle12, hbase_bnd, hcur12⟩ Entails.rfl)

theorem prostSubCursorOwn_rejoin_ptsTo (basePtr : BitVec 64) (dq : Dfrac)
    (baseBs cur : List (BitVec 8))
    (hle : cur.length ≤ baseBs.length) (hbase_bnd : basePtr.toNat + baseBs.length ≤ 2 ^ 64)
    (hcur : cur = baseBs.drop (baseBs.length - cur.length)) :
    let k := baseBs.length - cur.length
    (ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ⊢
      ptsTo basePtr dq baseBs := by
  intro k
  have hk_len : (baseBs.take k).length = k := List.length_take_of_le (by omega)
  have hcat : baseBs = baseBs.take k ++ cur := by
    conv_lhs => rw [← List.take_append_drop k baseBs, ← hcur]
  rw [sepConj_comm]; apply Entails.of_eq; conv_rhs => rw [hcat]
  rw [ptsTo_append (addr := basePtr) (dq := dq) (bs1 := baseBs.take k) (bs2 := cur)
    (by rw [hk_len]; omega), hk_len]

/-! ## 4. `ProstDecodeErrOwn`, `DecodeError::{from, push}`, & Heap Budget Combinators -/

@[expose] def prostErrStepPhys : Nat := 1081344
@[expose] def prostErrStepSlots : Nat := 36

theorem malloc_72_le_step :
    mallocPhysCost 72 ≤ prostErrStepPhys ∧ mallocSlotsCost 72 ≤ prostErrStepSlots := by decide

theorem prostKindNonOwning_of_word0 (k : Nat) (hk : k < 11) (tail : List (BitVec 8)) :
    ProstKindNonOwning (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tail) := by
  refine ⟨k, hk, ?_⟩
  have hlen : (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)).length = 8 := length_leBytes64 _
  rw [List.take_append_of_le_length (Nat.le_of_eq hlen.symm),
      List.take_of_length_le (Nat.le_of_eq hlen)]

theorem prostDecodeErrOwn_of_from (block : BitVec 64 → Nat → SepProp)
    (errPtr : BitVec 64) (kindBytes : List (BitVec 8)) (maxStack : Nat)
    (hkind : ProstKindNonOwning kindBytes) :
    ProstDecodeErrorInnerOwn block errPtr kindBytes 0 [] ⊢ ProstDecodeErrOwn block errPtr maxStack := by
  unfold ProstDecodeErrorInnerOwn ProstDecodeErrOwn
  apply sepExists_elim; intro stackPtr; apply pure_sepConj_elim_left; intro hpure
  refine Entails.trans ?_ (sepExists_intro _ kindBytes)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ [])
  refine pure_sepConj_intro_left ⟨hpure.1, hkind, Nat.zero_le _, Nat.le_refl 0⟩ ?_
  exact Entails.trans (pure_sepConj_intro_left hpure Entails.rfl)
    (sepExists_intro (fun sp => ⌜_⌝ ∗ ptsToU64 errPtr .full (BitVec.ofNat 64 0) ∗
      ptsToU64 (errPtr + 8#64) .full sp ∗ ptsToU64 (errPtr + 16#64) .full (BitVec.ofNat 64 [].length) ∗
      ptsTo (errPtr + 24#64) .full kindBytes ∗ block errPtr 72 ∗ ProstStackBufOwn block 0 sp []) stackPtr)

theorem prostDecodeErrOwn_mono (block : BitVec 64 → Nat → SepProp)
    (errPtr : BitVec 64) {k1 k2 : Nat} (hle : k1 ≤ k2) :
    ProstDecodeErrOwn block errPtr k1 ⊢ ProstDecodeErrOwn block errPtr k2 := by
  unfold ProstDecodeErrOwn
  apply sepExists_elim; intro kindBytes; apply sepExists_elim; intro stackCap
  apply sepExists_elim; intro es; apply pure_sepConj_elim_left; rintro ⟨hne, hkind, hes, hcap⟩
  refine Entails.trans ?_ (sepExists_intro _ kindBytes)
  refine Entails.trans ?_ (sepExists_intro _ stackCap)
  refine Entails.trans ?_ (sepExists_intro _ es)
  exact pure_sepConj_intro_left ⟨hne, hkind, Nat.le_trans hes hle, hcap⟩ Entails.rfl

theorem prostPushBudget_of_step {cap len pa sa : Nat}
    (hlen : len ≤ 5) (hcap : cap ≤ 4 * len)
    (hp : prostErrStepPhys ≤ pa) (hs : prostErrStepSlots ≤ sa) :
    ProstPushBudgetOk cap len pa sa ∧
      pa - prostErrStepPhys ≤ prostPushPhysAfter cap len pa ∧
      sa - prostErrStepSlots ≤ prostPushSlotsAfter cap len sa ∧
      prostPushCapAfter cap len ≤ 4 * (len + 1) := by
  unfold ProstPushBudgetOk prostPushPhysAfter prostPushSlotsAfter prostPushCapAfter
  unfold prostErrStepPhys at hp ⊢; unfold prostErrStepSlots at hs ⊢
  by_cases hlt : len < cap
  · simp only [hlt, ↓reduceIte]; exact ⟨trivial, by omega, by omega, by omega⟩
  · simp only [hlt, ↓reduceIte]
    have hgrow_le : prostRawVecGrowOneCap cap ≤ 10 := by
      unfold prostRawVecGrowOneCap; simp only [Nat.max_def]; split_ifs <;> omega
    have h32_lt : 32 * prostRawVecGrowOneCap cap < MMAP_THRESHOLD := by
      have hm : MMAP_THRESHOLD = 131052 := rfl; omega
    have h32_max : 32 * prostRawVecGrowOneCap cap ≤ MAX_MALLOC_REQ := by
      have hmax : MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
    have hmc : mallocPhysCost (32 * prostRawVecGrowOneCap cap) ≤ 1081344 := by
      unfold mallocPhysCost; simp only [h32_lt, ↓reduceIte, Nat.min_def]; split_ifs <;> omega
    have hms : mallocSlotsCost (32 * prostRawVecGrowOneCap cap) = 32 := by
      unfold mallocSlotsCost; simp [h32_lt]
    have hcap4 : prostRawVecGrowOneCap cap ≤ 4 * (len + 1) := by
      unfold prostRawVecGrowOneCap; simp only [Nat.max_def]; split_ifs <;> omega
    unfold ProstGrowBudgetOk prostGrowPhysAfter prostGrowSlotsAfter reallocPhysCost reallocSlotsCost
    by_cases hpos : 0 < cap <;> simp only [hpos, ↓reduceIte, hms] <;>
      exact ⟨⟨h32_max, by omega, by omega⟩, by omega, by omega, hcap4⟩

theorem prostDecodeErrOwn_of_push (block : BitVec 64 → Nat → SepProp)
    (errPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap k : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (hne : errPtr ≠ 0#64) (hkind : ProstKindNonOwning kindBytes)
    (hes : es.length ≤ k) (hcap_after : prostPushCapAfter cap es.length ≤ 4 * (es.length + 1)) :
    ProstDecodeErrorInnerOwn block errPtr kindBytes
        (prostPushCapAfter cap es.length) (es ++ [entry]) ⊢
      ProstDecodeErrOwn block errPtr (k + 1) := by
  unfold ProstDecodeErrOwn
  refine Entails.trans ?_ (sepExists_intro _ kindBytes)
  refine Entails.trans ?_ (sepExists_intro _ (prostPushCapAfter cap es.length))
  refine Entails.trans ?_ (sepExists_intro _ (es ++ [entry]))
  have hlen_app : (es ++ [entry]).length = es.length + 1 := by simp
  refine pure_sepConj_intro_left ⟨hne, hkind, ?_, ?_⟩ Entails.rfl
  · rw [hlen_app]; omega
  · rw [hlen_app]; exact hcap_after

/-! ## 5. Generic Byte-Relocatability (`Relocatable`), Slice Append, & `.rodata` Helpers -/

@[expose] def Relocatable (sz : Nat) (P : BitVec 64 → SepProp) : Prop :=
  ∀ src : BitVec 64, src.toNat + sz ≤ 2 ^ 64 →
    P src ⊢ ∃ₛ bs : List (BitVec 8), ∃ₛ H : SepProp,
      ⌜bs.length = sz ∧
        ∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst⌝ ∗
      ptsTo src .full bs ∗ H

theorem relocatable_emp : Relocatable 0 (fun _ => emp) := by
  intro src _
  refine Entails.trans ?_ (sepExists_intro _ [])
  refine Entails.trans ?_ (sepExists_intro _ emp)
  rw [ptsTo_nil, emp_sepConj]
  exact pure_sepConj_intro_left ⟨rfl, fun _ _ => by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩
    Entails.rfl

theorem relocatable_ptsTo {bs0 : List (BitVec 8)} {sz : Nat} (hlen : bs0.length = sz) :
    Relocatable sz (fun p => ptsTo p .full bs0) := by
  intro src _
  refine Entails.trans ?_ (sepExists_intro _ bs0)
  refine Entails.trans ?_ (sepExists_intro _ emp)
  rw [sepConj_emp]
  exact pure_sepConj_intro_left ⟨hlen, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩ Entails.rfl

theorem relocatable_ptsToU64 (w : BitVec 64) : Relocatable 8 (fun p => ptsToU64 p .full w) :=
  relocatable_ptsTo (length_leBytes64 w)

theorem relocatable_sepConj {sz1 sz2 : Nat} {P1 P2 : BitVec 64 → SepProp}
    (h1 : Relocatable sz1 P1) (h2 : Relocatable sz2 P2) :
    Relocatable (sz1 + sz2) (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 sz1)) := by
  intro src hbnd
  have hbnd1 : src.toNat + sz1 ≤ 2 ^ 64 := by omega
  have hbnd2 : (src + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 := by
    by_cases hlt : src.toNat + sz1 < 2 ^ 64
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : sz1 < 2 ^ 64), Nat.mod_eq_of_lt hlt]; omega
    · have hz2 : sz2 = 0 := by omega
      subst hz2; have := (src + BitVec.ofNat 64 sz1).isLt; omega
  refine Entails.trans (sepConj_mono (h1 src hbnd1) (h2 (src + BitVec.ofNat 64 sz1) hbnd2)) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs1
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H1
  rw [sepExists_sepConj_right]; apply sepExists_elim; intro bs2
  rw [sepExists_sepConj_right]; apply sepExists_elim; intro H2
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜bs1.length = sz1 ∧ ∀ dst : BitVec 64, dst.toNat + sz1 ≤ 2 ^ 64 → (ptsTo dst .full bs1 ∗ H1) ⊢ P1 dst⌝ ∗
    (⌜bs2.length = sz2 ∧ ∀ dst : BitVec 64, dst.toNat + sz2 ≤ 2 ^ 64 → (ptsTo dst .full bs2 ∗ H2) ⊢ P2 dst⌝ ∗
     ((ptsTo src .full bs1 ∗ ptsTo (src + BitVec.ofNat 64 sz1) .full bs2) ∗ (H1 ∗ H2)))) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen1, hmk1⟩
  apply pure_sepConj_elim_left; rintro ⟨hlen2, hmk2⟩
  refine Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2))
  refine Entails.trans ?_ (sepExists_intro _ (H1 ∗ H2))
  have hcat_src : (ptsTo src .full bs1 ∗ ptsTo (src + BitVec.ofNat 64 sz1) .full bs2) =
      ptsTo src .full (bs1 ++ bs2) := by
    rw [ptsTo_append (addr := src) (dq := .full) (bs1 := bs1) (bs2 := bs2)
      (by rw [hlen1, hlen2]; omega), hlen1]
  rw [hcat_src]
  refine pure_sepConj_intro_left ⟨by simp [hlen1, hlen2], fun dst hdst => ?_⟩ Entails.rfl
  have hdst1 : dst.toNat + sz1 ≤ 2 ^ 64 := by omega
  have hdst2 : (dst + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 := by
    by_cases hlt : dst.toNat + sz1 < 2 ^ 64
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : sz1 < 2 ^ 64), Nat.mod_eq_of_lt hlt]; omega
    · have hz2 : sz2 = 0 := by omega
      subst hz2; have := (dst + BitVec.ofNat 64 sz1).isLt; omega
  rw [ptsTo_append (addr := dst) (dq := .full) (bs1 := bs1) (bs2 := bs2)
    (by rw [hlen1, hlen2]; omega), hlen1]
  exact Entails.trans (by sep_perm) (sepConj_mono (hmk1 dst hdst1) (hmk2 (dst + BitVec.ofNat 64 sz1) hdst2))

theorem relocatable_extra_right {sz : Nat} {P : BitVec 64 → SepProp} (H0 : SepProp)
    (hP : Relocatable sz P) : Relocatable sz (fun p => P p ∗ H0) := by
  intro src hbnd
  refine Entails.trans (sepConj_mono_left H0 (hP src hbnd)) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H
  rw [sepConj_assoc, sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hlen, hmk⟩
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ (H ∗ H0))
  refine pure_sepConj_intro_left ⟨hlen, fun dst hdst => ?_⟩ (by sep_perm)
  rw [← sepConj_assoc]; exact sepConj_mono_left H0 (hmk dst hdst)

theorem relocatable_exists {α : Sort _} {sz : Nat} {Φ : α → BitVec 64 → SepProp}
    (hΦ : ∀ x, Relocatable sz (Φ x)) : Relocatable sz (fun p => ∃ₛ x : α, Φ x p) := by
  intro src hbnd; apply sepExists_elim; intro x
  refine Entails.trans (hΦ x src hbnd) ?_
  apply sepExists_elim; intro bs; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hmk⟩
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  exact pure_sepConj_intro_left
    ⟨hlen, fun dst hdst => Entails.trans (hmk dst hdst) (sepExists_intro (fun y => Φ y dst) x)⟩
    Entails.rfl

theorem relocatable_spqrByteVecOwn (block : BitVec 64 → Nat → SepProp) (v : List (BitVec 8)) :
    Relocatable 24 (fun p => SpqrByteVecOwn block p .full v) := by
  unfold SpqrByteVecOwn
  refine relocatable_exists fun cap => relocatable_exists fun bufPtr => ?_
  intro src hbnd; apply pure_sepConj_elim_left; rintro ⟨_, hle, hcap63, hnz, hbuf_bnd⟩
  have hrel3 : Relocatable 24 (fun p =>
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        (ptsToU64 (p + 8#64) .full bufPtr ∗
         ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 v.length))) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full v ∗
         (if Dfrac.full = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
          else emp))) := by
    refine relocatable_extra_right _ ?_
    have h := relocatable_sepConj (relocatable_ptsToU64 (BitVec.ofNat 64 cap))
      (relocatable_sepConj (relocatable_ptsToU64 bufPtr)
        (relocatable_ptsToU64 (BitVec.ofNat 64 v.length)))
    have h16 : ∀ p : BitVec 64, (p + 8#64) + 8#64 = p + 16#64 := fun p => by
      rw [BitVec.add_assoc]; rfl
    simpa only [show BitVec.ofNat 64 8 = 8#64 from rfl, h16] using h
  refine Entails.trans (by dsimp only; sep_perm) (Entails.trans (hrel3 src hbnd) ?_)
  apply sepExists_elim; intro bs; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hmk⟩
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left ⟨hlen, fun dst hdst => ?_⟩ Entails.rfl
  exact pure_sepConj_intro_left ⟨hdst, hle, hcap63, hnz, hbuf_bnd⟩
    (Entails.trans (hmk dst hdst) (by dsimp only; sep_perm))

theorem relocatable_spqrByteVecSliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ (vecs : List (List (BitVec 8))),
      Relocatable (vecs.length * 24) (fun p => SpqrByteVecSliceOwn block p .full vecs)
  | [] => relocatable_emp
  | v :: vs => by
    have h := relocatable_sepConj (relocatable_spqrByteVecOwn block v)
      (relocatable_spqrByteVecSliceOwn block vs)
    rw [show 24 + vs.length * 24 = (v :: vs).length * 24 by simp [List.length_cons]; omega] at h
    exact h

theorem spqrByteVecSliceOwn_append_singleton (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (vecs : List (List (BitVec 8))) (v : List (BitVec 8)) (ptr : BitVec 64),
      (SpqrByteVecSliceOwn block ptr dq vecs ∗
        SpqrByteVecOwn block (ptr + BitVec.ofNat 64 (vecs.length * 24)) dq v) ⊢
        SpqrByteVecSliceOwn block ptr dq (vecs ++ [v])
  | [], v, ptr => by
    simp only [List.nil_append, List.length_nil, Nat.zero_mul,
      SpqrByteVecSliceOwn, emp_sepConj, sepConj_emp]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact Entails.rfl
  | w :: ws, v, ptr => by
    simp only [List.cons_append, SpqrByteVecSliceOwn, sepConj_assoc]
    have hmul : (w :: ws).length * 24 = 24 + ws.length * 24 := by simp only [List.length_cons]; omega
    have hptr : ptr + BitVec.ofNat 64 ((w :: ws).length * 24) =
        (ptr + 24#64) + BitVec.ofNat 64 (ws.length * 24) := by
      rw [hmul, BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 24 = 24#64 from rfl]
    rw [hptr]
    exact sepConj_mono_right _ (spqrByteVecSliceOwn_append_singleton block dq ws v (ptr + 24#64))

/-! ## 6. `.rodata` Extraction, `Reaches` Helpers, & Linear Heap Budgets -/

theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
      (by omega) hrel hlen

theorem reaches_with_roData {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {callerAtom : Carbon.ObjLink.CodeAtom} {atom : ObjDataAtom} {pl : LinkPlacement}
    {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hsplit : state ⊢ state ∗ ctx) (hcode : ctx ⊢ CodeAtomLoaded callerAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : let ctx' := ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes
      (ctx' ⊢ ctx) → (ctx' ⊢ CodeAtomLoaded callerAtom pl) →
      (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) post)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    Reaches onExit pc state post := by
  have hout : ctx ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl))
        (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  have hpre : state ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (by sep_perm))
  refine Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hsub : (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ⊢ ctx :=
    sepConj_elim_left _ _
  exact hk hsub (Entails.trans hsub hcode) (by omega)

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) : Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (Entails.of_eq (sepConj_emp _).symm))
    (Reaches.pure_left False.elim)

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_pull_exists_4 {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right,
      sepExists_sepConj_right, sepExists_sepConj_right]
  exact Reaches.exists_left hk

@[expose] def mergePhysNeed {M : Type}
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (C E k : Nat) (wt : WireType) (m : M) (bs : List (BitVec 8)) (depth : Nat) : Nat :=
  match mergeMessage mf wt m bs depth with
  | .ok (_, bs') => C * (bs.length - bs'.length)
  | .error _ => C * bs.length + (k + 1) * E

@[expose] def mergeSlotsNeed {M : Type}
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (Cs Es k : Nat) (wt : WireType) (m : M) (bs : List (BitVec 8)) (depth : Nat) : Nat :=
  mergePhysNeed mf Cs Es k wt m bs depth

theorem mergePhysNeed_le_linear {M : Type}
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (C E k : Nat) (wt : WireType) (m : M) (bs : List (BitVec 8)) (depth : Nat) :
    mergePhysNeed mf C E k wt m bs depth ≤ C * bs.length + (k + 1) * E := by
  unfold mergePhysNeed
  rcases mergeMessage mf wt m bs depth with _ | ⟨_, bs'⟩
  · exact Nat.le_refl _
  · dsimp only
    exact Nat.le_trans (Nat.mul_le_mul_left C (Nat.sub_le bs.length bs'.length))
      (Nat.le_add_right _ _)

end LibsignalBinary.Proofs.Spqr.ProtoMergeBase
