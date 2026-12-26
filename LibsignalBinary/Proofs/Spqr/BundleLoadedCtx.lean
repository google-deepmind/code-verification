/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.Spec
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Unaccel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ErrorFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs
public import LibsignalBinary.Proofs.Spqr.Poly -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedSend -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.ProtoDropBase
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1State -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeState -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
public import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase
public import LibsignalBinary.Proofs.Spqr.MsgVarint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
public import LibsignalBinary.Proofs.Spqr.KdfAuthUpdate -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfAuthBase
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# `libsignal-cli` SPQR v1.6.0 Placement & Primary Loaded Context (`BundleLoadedCtx`)

Defines `SpqrFullPlacement`, duplicate-free primary-atom `SpqrFullLoadedCtx` (`220` primary
`GeneratedLean.SpqrAtoms`, omitting the 12 unreachable `CodeAtom`s), and cross-unit merged
`.rodata` `SpqrExtRoCtx` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.BundleLoadedCtx

open AtomSep (Entails SepPersistent SepProp)
open AtomSep.ObjLink (AtomId CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.RustStd (
  rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrPlacement)
open LibsignalBinary.Proofs.Spqr.Defs (spqrDecodeVarintSlowSym spqrStatesFromPbSym)
open LibsignalBinary.Proofs.Spqr.CpuCheck (initAtom onceCallSym storageAtom)
open LibsignalBinary.Proofs.Spqr.Gf16Unaccel (Gf16UnaccelPlacement gf16MulAtom)
open LibsignalBinary.Proofs.Spqr.Gf16 (Gf16Placement)
open LibsignalBinary.Proofs.Spqr.RawVec (SpqrRawVecPlacement)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (SpqrErrorFmtCodeCtx SpqrErrorFmtPlacement)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (SpqrMsgFmtPlacement spqrMessageDeserializeAtom
  spqrMessageSerializeAtom)
open LibsignalBinary.Proofs.Spqr.Poly (PolyLoadedCtx PolyPlacement)
open LibsignalBinary.Proofs.Spqr.ChunkedSend (SpqrChunkedSendCodeCtx SpqrChunkedSendPlacement)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (SpqrKdfAuthCodeCtx SpqrKdfAuthPlacement
  kdfAuthFromPbAtom kdfHmacFinAtom kdfHmacNewAtom)
open LibsignalBinary.Proofs.Spqr.ChainDefs (SpqrChainPlacement chainAddEpochAtom
  chainAddEpochInfoAtom chainFromAtom chainFromPbAtom chainFromVnAtom chainIntoPbAtom chainNewAtom
  chainNextInfoAtom chainRecvKeyAtom chainSendKeyAtom chainStartInfoAtom cst16Offf0Atom
  dropChainAtom dropOptChainPbAtom dropSliceChainEpochAtom dropSliceEpochPbAtom hkdfToSliceAtom
  nextKeyInternalAtom sliceConcatAtom vecDequeChainEpochGrowAtom)
open LibsignalBinary.Proofs.Spqr.ProtoDropBase (ProtoDropCodeCtx ProtoDropPlacement
  dropGluePbChunkedCt1ReceivedAtom dropGluePbChunkedEkSentCt1ReceivedAtom
  dropGluePbChunkedHeaderReceivedAtom dropGluePbChunkedHeaderSentAtom
  dropGluePbChunkedNoHeaderReceivedAtom dropGluePbInnerStateAtom dropGluePbInnerStateJtAtom
  dropGluePbUnchunkedCt1SentEkReceivedAtom dropGluePqRatchetStatePbAtom dropGlueStatesAtom
  dropGlueStatesJtAtom dropGlueUnchunkedCt1SentAtom dropGlueUnchunkedEkSentAtom)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1State (ProtoMergeV1CodeCtx ProtoMergeV1Placement)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (ProtoEncodePlacement ProtoEncodedLenCodeCtx
  bytesEncodeRepeatedAtom bytesMergeAtom decodeVarintAtom encodeVarintAtom msgEncAuthenticatorAtom
  msgEncChainParamsAtom msgEncEpochDirectionAtom msgEncPolyDecoderAtom msgEncPolyEncoderAtom
  msgEncUcCt1SentAtom msgEncUcEkSentCt1RecvAtom pqRatchetEncodeToVecAtom pqRatchetEncodeToVecJtAtom
  skipFieldAtom)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeState (ProstErrorPlacement ProtoDecodePlacement)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (SpqrStatesFromPbCodeCtx
  SpqrStatesFromPbPlacement ct1SentFromPbAtom ekSentCt1RecvFromPbAtom
  statesFromPbAtom statesFromPbCallOffsets)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (SpqrStatesIntoPbCodeCtx
  SpqrStatesIntoPbPlacement)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (SpqrRecvCodeCtx SpqrRecvPlacement
  ct1AckRecvEkChunkAtom ct1RecvRecvCt2ChunkAtom ct1SentEkRecvSendCt2Atom ct1SentRecvEkAtom
  ct2SampledRecvNextEpochAtom ctLabelAtom dropGlueChunkedCt1RecvAtom dropGlueChunkedCt2SampledAtom
  dropGlueChunkedEkRecvCt1SampledAtom dropGlueChunkedEkSentCt1RecvAtom dropGlueChunkedHeaderSentAtom
  ekRecvCt1SampledRecvCt1AckAtom ekSentCt1RecvRecvCt2ChunkAtom hdrLabelAtom
  headerSentRecvCt1ChunkAtom isNonZeroAtom keysSampledRecvCt1ChunkAtom noHdrRecvHdrChunkAtom
  sckaLabelAtom sendCt2EncoderAtom statesRecvJtAtom)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrInitApiCodeCtx SpqrInitApiPlacement authNewAtom)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (SpqrTopApiPlacement)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeChainParamsAtom mergeEpochDirectionAtom
  spqrDecodeStateAtom)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers)
open LibsignalBinary.Proofs.Spqr.MsgVarint (spqrEncodeVarintAtom)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.KdfAuthUpdate (authUpdateAtom lanon138Atom)
open LibsignalBinary.Proofs.Spqr.KdfAuthBase (authMacHdrAtom hkdfToVecAtom)
open LibsignalBinary.Generated.Spqr (cst16_off0Atom cst16_off100Atom cst16_off10Atom
  cst16_off1f0Atom cst16_off20Atom cst16_off30Atom cst16_off40Atom cst16_off50Atom cst16_off60Atom
  cst16_off70Atom cst16_offa0Atom cst16_offb0Atom cst32_off0Atom cst32_off40Atom cst8_off0Atom
  cst8_off48Atom str1_1_offad3Atom)

instance instDecidableAtomNoVeneers (pl : LinkPlacement) (id : AtomId) (offs : List Nat) :
    Decidable (AtomNoVeneers pl id offs) := by
  unfold AtomNoVeneers; infer_instance

theorem mkStatesFromPbPlacement {pl : LinkPlacement}
    (hsym : pl.symAddr spqrStatesFromPbSym = pl.atomAddr statesFromPbAtom.id := by decide)
    (h1 : ([0x58, 0xc4, 0xe8, 0x110, 0x124, 0x138, 0x14c, 0x170, 0x1ac].all
      fun off => pl.veneerAt ct1SentFromPbAtom.id off == none) = true := by decide)
    (h2 : ([0x4c, 0x9c, 0xd4, 0xe8, 0xfc, 0x124, 0x144].all
      fun off => pl.veneerAt ekSentCt1RecvFromPbAtom.id off == none) = true := by decide)
    (h3 : (statesFromPbCallOffsets.all
      fun off => pl.veneerAt statesFromPbAtom.id off == none) = true := by decide) :
    SpqrStatesFromPbPlacement pl :=
  { sym_states_from_pb := hsym
    ven_ct1_sent := fun off hm => beq_iff_eq.mp (List.all_eq_true.mp h1 off hm)
    ven_ek_sent_ct1 := fun off hm => beq_iff_eq.mp (List.all_eq_true.mp h2 off hm)
    ven_states_from_pb := fun off hm => beq_iff_eq.mp (List.all_eq_true.mp h3 off hm) }

/-- Complete static symbol-to-atom, alignment, and veneer-absence placement bundle across all
`Spqr` subsystems, with every field defaulted via `:= by exact {}` or `:= by decide`. -/
structure SpqrFullPlacement (pl : LinkPlacement) : Prop where
  base : SpqrPlacement pl := by exact {}
  initApi : SpqrInitApiPlacement pl := by exact {}
  kdfAuth : SpqrKdfAuthPlacement pl := by exact {}
  poly : PolyPlacement pl := by exact {}
  chain : SpqrChainPlacement pl := by exact {}
  msgFmt : SpqrMsgFmtPlacement pl := by exact {}
  errorFmt : SpqrErrorFmtPlacement pl := by exact {}
  chunkedSend : SpqrChunkedSendPlacement pl := by exact {}
  statesFromPb : SpqrStatesFromPbPlacement pl := by
    exact LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.mkStatesFromPbPlacement
  statesIntoPb : SpqrStatesIntoPbPlacement pl := by exact {}
  recv : SpqrRecvPlacement pl := by exact {}
  topApi : SpqrTopApiPlacement pl := by exact {}
  protoEncode : ProtoEncodePlacement pl := by exact {}
  protoDrop : ProtoDropPlacement pl := by exact {}
  protoMergeV1 : ProtoMergeV1Placement pl := by exact {}
  prostErr : ProstErrorPlacement pl := by exact {}
  protoDecode : ProtoDecodePlacement pl := by
    refine { v1 := ?_, rawVec := ?_, prostErr := ?_ } <;> exact {}
  rawVec : SpqrRawVecPlacement pl := by exact {}
  gf16 : Gf16Placement pl := by exact {}
  gf16Unaccel : Gf16UnaccelPlacement pl := by exact {}
  sym_decode_varint_slow :
    pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide
  ven_decode_varint_slow : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide
  storage_bound : (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48 := by decide
  sym_once_call : pl.symAddr onceCallSym = pl.atomAddr
    rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id := by decide
  ven_once_cas1 : pl.veneerAt
    rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none := by decide
  ven_once_cas2 : pl.veneerAt
    rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none := by decide
  ven_once_swp : pl.veneerAt
    rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none := by decide
  ven_cpu_init : pl.veneerAt initAtom.id 0x28 = none := by decide

@[expose] def SpqrPrimaryExtra0 (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded dropOptChainPbAtom pl ∗ CodeAtomLoaded dropGluePbInnerStateAtom pl ∗
  CodeAtomLoaded dropChainAtom pl ∗ CodeAtomLoaded dropGluePqRatchetStatePbAtom pl ∗
  CodeAtomLoaded dropGlueStatesAtom pl ∗ CodeAtomLoaded dropGlueChunkedCt2SampledAtom pl ∗
  CodeAtomLoaded dropGlueChunkedEkRecvCt1SampledAtom pl ∗
  CodeAtomLoaded dropGlueChunkedHeaderSentAtom pl ∗ CodeAtomLoaded dropGlueChunkedCt1RecvAtom pl ∗
  CodeAtomLoaded dropGlueChunkedEkSentCt1RecvAtom pl ∗
  CodeAtomLoaded dropGlueUnchunkedCt1SentAtom pl ∗ CodeAtomLoaded dropGlueUnchunkedEkSentAtom pl ∗
  CodeAtomLoaded dropGluePbChunkedHeaderSentAtom pl ∗
  CodeAtomLoaded dropGluePbChunkedCt1ReceivedAtom pl ∗
  CodeAtomLoaded dropGluePbChunkedHeaderReceivedAtom pl ∗
  CodeAtomLoaded dropGluePbChunkedNoHeaderReceivedAtom pl ∗
  CodeAtomLoaded dropGluePbChunkedEkSentCt1ReceivedAtom pl ∗
  CodeAtomLoaded dropGluePbUnchunkedCt1SentEkReceivedAtom pl ∗
  CodeAtomLoaded dropSliceChainEpochAtom pl ∗ CodeAtomLoaded dropSliceEpochPbAtom pl ∗
  CodeAtomLoaded skipFieldAtom pl ∗ CodeAtomLoaded bytesEncodeRepeatedAtom pl ∗
  CodeAtomLoaded bytesMergeAtom pl ∗ CodeAtomLoaded decodeVarintAtom pl ∗
  CodeAtomLoaded encodeVarintAtom pl ∗ CodeAtomLoaded decodeVarintSlowAtom pl ∗
  CodeAtomLoaded mergeChainParamsAtom pl ∗ CodeAtomLoaded mergeEpochDirectionAtom pl ∗
  CodeAtomLoaded msgEncChainParamsAtom pl ∗ CodeAtomLoaded msgEncAuthenticatorAtom pl
instance instSepPersistentSpqrPrimaryExtra0 (pl : LinkPlacement) :
    SepPersistent (SpqrPrimaryExtra0 pl) := by unfold SpqrPrimaryExtra0; infer_instance

@[expose] def SpqrPrimaryExtra1 (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded msgEncPolyDecoderAtom pl ∗ CodeAtomLoaded msgEncPolyEncoderAtom pl ∗
  CodeAtomLoaded msgEncEpochDirectionAtom pl ∗ CodeAtomLoaded msgEncUcEkSentCt1RecvAtom pl ∗
  CodeAtomLoaded msgEncUcCt1SentAtom pl ∗ CodeAtomLoaded chainFromAtom pl ∗
  CodeAtomLoaded spqrDecodeStateAtom pl ∗ CodeAtomLoaded spqrEncodeVarintAtom pl ∗
  CodeAtomLoaded chainFromVnAtom pl ∗ CodeAtomLoaded spqrRecvAtom pl ∗
  CodeAtomLoaded kdfAuthFromPbAtom pl ∗ CodeAtomLoaded statesRecvAtom pl ∗
  CodeAtomLoaded headerSentRecvCt1ChunkAtom pl ∗ CodeAtomLoaded ct1SentRecvEkAtom pl ∗
  CodeAtomLoaded authNewAtom pl ∗ CodeAtomLoaded authUpdateAtom pl ∗
  CodeAtomLoaded authMacHdrAtom pl ∗ CodeAtomLoaded ekRecvCt1SampledRecvCt1AckAtom pl ∗
  CodeAtomLoaded ct1RecvRecvCt2ChunkAtom pl ∗ CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl ∗
  CodeAtomLoaded ct1AckRecvEkChunkAtom pl ∗ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl ∗
  CodeAtomLoaded spqrMessageDeserializeAtom pl ∗ CodeAtomLoaded spqrMessageSerializeAtom pl ∗
  CodeAtomLoaded vecDequeChainEpochGrowAtom pl ∗ CodeAtomLoaded ct2SampledRecvNextEpochAtom pl ∗
  CodeAtomLoaded nextKeyInternalAtom pl ∗ CodeAtomLoaded chainNewAtom pl ∗
  CodeAtomLoaded chainFromPbAtom pl ∗ CodeAtomLoaded chainIntoPbAtom pl
instance instSepPersistentSpqrPrimaryExtra1 (pl : LinkPlacement) :
    SepPersistent (SpqrPrimaryExtra1 pl) := by unfold SpqrPrimaryExtra1; infer_instance

@[expose] def SpqrPrimaryExtra2 (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded chainRecvKeyAtom pl ∗ CodeAtomLoaded chainSendKeyAtom pl ∗
  CodeAtomLoaded chainAddEpochAtom pl ∗ CodeAtomLoaded noHdrRecvHdrChunkAtom pl ∗
  CodeAtomLoaded keysSampledRecvCt1ChunkAtom pl ∗ CodeAtomLoaded hkdfToVecAtom pl ∗
  CodeAtomLoaded hkdfToSliceAtom pl ∗ CodeAtomLoaded isNonZeroAtom pl ∗
  CodeAtomLoaded sendCt2EncoderAtom pl ∗ CodeAtomLoaded gf16MulAtom pl ∗
  CodeAtomLoaded sliceConcatAtom pl ∗ CodeAtomLoaded kdfHmacNewAtom pl ∗
  CodeAtomLoaded kdfHmacFinAtom pl ∗ CodeAtomLoaded pqRatchetEncodeToVecAtom pl ∗
  RODataAtomLoaded cst16_off1f0Atom pl ∗ RODataAtomLoaded cst16_offa0Atom pl ∗
  RODataAtomLoaded cst16Offf0Atom pl ∗ RODataAtomLoaded ctLabelAtom pl ∗
  RODataAtomLoaded lanon138Atom pl ∗ RODataAtomLoaded hdrLabelAtom pl ∗
  RODataAtomLoaded sckaLabelAtom pl ∗ RODataAtomLoaded chainNextInfoAtom pl ∗
  RODataAtomLoaded chainStartInfoAtom pl ∗ RODataAtomLoaded chainAddEpochInfoAtom pl ∗
  RODataAtomLoaded dropGluePbInnerStateJtAtom pl ∗ RODataAtomLoaded dropGlueStatesJtAtom pl ∗
  RODataAtomLoaded statesRecvJtAtom pl ∗ RODataAtomLoaded pqRatchetEncodeToVecJtAtom pl ∗
  RODataAtomLoaded str1_1_offad3Atom pl
instance instSepPersistentSpqrPrimaryExtra2 (pl : LinkPlacement) :
    SepPersistent (SpqrPrimaryExtra2 pl) := by unfold SpqrPrimaryExtra2; infer_instance

/-- Duplicate-free persistent `.text` and `.rodata` context of all 220 primary `GeneratedLean.SpqrAtoms`
atoms needed across live `Spqr` exports (omitting the 12 unreachable `CodeAtom`s). -/
@[expose] def SpqrFullLoadedCtx (pl : LinkPlacement) : SepProp :=
  ((PolyLoadedCtx pl ∗ SpqrErrorFmtCodeCtx pl) ∗
    (ProtoMergeV1CodeCtx pl ∗ ProtoEncodedLenCodeCtx pl)) ∗
  ((SpqrChunkedSendCodeCtx pl ∗ SpqrStatesFromPbCodeCtx pl ∗
      SpqrInitApiCodeCtx pl ∗ SpqrStatesIntoPbCodeCtx pl) ∗
    (SpqrPrimaryExtra0 pl ∗ SpqrPrimaryExtra1 pl ∗ SpqrPrimaryExtra2 pl))

instance instSepPersistentSpqrFullLoadedCtx (pl : LinkPlacement) :
    SepPersistent (SpqrFullLoadedCtx pl) := by unfold SpqrFullLoadedCtx; infer_instance

/-- Cross-unit `SHF_MERGE` `.rodata` constants referenced by `Spqr` whose primary `StaticAtomEntry`
owner in `libsignal-cli.elf` belongs to a sibling compilation unit. -/
@[expose] def SpqrExtRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst32_off0Atom pl ∗ RODataAtomLoaded cst32_off40Atom pl ∗
  RODataAtomLoaded cst16_offb0Atom pl ∗ RODataAtomLoaded cst16_off100Atom pl ∗
  RODataAtomLoaded cst8_off0Atom pl ∗ RODataAtomLoaded cst8_off48Atom pl ∗
  RODataAtomLoaded cst16_off0Atom pl ∗ RODataAtomLoaded cst16_off10Atom pl ∗
  RODataAtomLoaded cst16_off20Atom pl ∗ RODataAtomLoaded cst16_off30Atom pl ∗
  RODataAtomLoaded cst16_off40Atom pl ∗ RODataAtomLoaded cst16_off50Atom pl ∗
  RODataAtomLoaded cst16_off60Atom pl ∗ RODataAtomLoaded cst16_off70Atom pl

instance instSepPersistentSpqrExtRoCtx (pl : LinkPlacement) :
    SepPersistent (SpqrExtRoCtx pl) := by unfold SpqrExtRoCtx; infer_instance

theorem spqrLoaded_to_recvCodeCtx {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl) : ctx ⊢ SpqrRecvCodeCtx pl :=
  Entails.trans (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hctx hro))
    (by extract_loaded_ctx)

theorem spqrLoaded_to_kdfAuthCodeCtx {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl) : ctx ⊢ SpqrKdfAuthCodeCtx pl :=
  Entails.trans (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hctx hro))
    (by extract_loaded_ctx)

theorem spqrLoaded_to_protoDropCodeCtx {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ ProtoDropCodeCtx pl :=
  Entails.trans hctx (by extract_loaded_ctx)

end LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
