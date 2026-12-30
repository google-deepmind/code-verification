/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ErrorFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs
public import LibsignalBinary.Proofs.Spqr.MsgSerialize -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase
public import LibsignalBinary.Proofs.Spqr.PolyEncodeBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunk -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyAddChunk -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsg -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedSend -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfConcat -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfAuthUpdate -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
public import LibsignalBinary.Proofs.Spqr.KdfAuth -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase
public import LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNew -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainSendPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Chain -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
public import LibsignalBinary.Proofs.Spqr.ProtoDropBase
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeState -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeState -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
public import LibsignalBinary.Proofs.Spqr.InitApiDefs
public import LibsignalBinary.Proofs.Spqr.StatesRecv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# `libsignal-cli` SPQR v1.6.0 Full Subsystem Contract Bundle (`BundleSpec`)

Re-exports `SpqrFullPlacement`, `SpqrFullLoadedCtx`, and `SpqrExtRoCtx` (`BundleLoadedCtx`) and
defines `SpqrFullContracts` across all 32 `SpqrAtoms` exports plus internal entrypoints in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Spqr.BundleSpec
export LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrFullPlacement SpqrFullLoadedCtx SpqrExtRoCtx spqrLoaded_to_recvCodeCtx
)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac SepPersistent SepProp emp ptsToU8)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_HEAP_PHYS_INIT MAX_MALLOC_REQ mallocPhysCost
  mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memmoveSpec)
open VerifiedLibraries.RustStd (FmtWriteVtable aarch64Cas4AcqSpec aarch64Swp4RelSpec
  rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom rdlAllocSpec
  rdlReallocGrowSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec rustNoAllocShimSym
  rustReallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator Chain ChainEpoch ChainEpochPB ChainPB
  ChainParamsPB Chunk Direction EncodingError Epoch EpochSecret Error Message MlKem Params
  PolyDecoder PolyEncoder PolynomialError PqRatchetState ProtoPolynomialDecoder
  ProtoPolynomialEncoder States V1State Version VersionNegotiationPB spqrAuthApi spqrPolyApi)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType encodeState)
open LibsignalBinary.Proofs.Wire.Prost (ProstCodeCtx prostDecodeErrorFromSpec)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrExtRoCtx SpqrFullLoadedCtx SpqrFullPlacement
  spqrLoaded_to_kdfAuthCodeCtx spqrLoaded_to_protoDropCodeCtx spqrLoaded_to_recvCodeCtx)
open LibsignalBinary.Proofs.Spqr.Defs (extFormatInnerSym extLibcruxHmacSym extMemcpySym
  extProstDecodeErrorFromSym extRustDeallocSym spqrAuthMacHdrSym spqrAuthUpdateSym
  spqrChainAddEpochSym spqrChainFromPbSym spqrChainFromVnSym spqrChainIntoPbSym spqrChainSendKeySym
  spqrCt1RecvSendEkChunkSym spqrCt1SampledSendCt1ChunkSym spqrCt2SampledSendCt2ChunkSym
  spqrDecodeStateSym spqrDecodeVarintSlowSym spqrEkRecvCt1SampledSendCt1ChunkSym spqrErrorFmtSym
  spqrGrowOneChainEpochSym spqrGrowOneGf16Sym spqrGrowOnePolySym spqrGrowOnePtSliceSym
  spqrGrowOnePtSym spqrHeaderSentSendEkChunkSym spqrHkdfToVecSym spqrInitialStateSym
  spqrKeysSampledSendHdrChunkSym spqrMessageSerializeSym spqrPolyDecoderAddChunkSym
  spqrPolyDecoderDecodedMsgSym spqrPolyEncoderEncodeBytesSym spqrPolyEncoderNextChunkSym spqrRecvSym
  spqrStatesFromPbSym spqrStatesIntoPbSym spqrVecDequeChainEpochGrowSym)
open LibsignalBinary.Proofs.Spqr.RelocOwn (Relocatable)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps getauxvalHwcapSym hwcapCallSpec
  onceCallSym spqrOnceCallInitSpec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv spqrOnceCallUnpackedSpec)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap rawVecGrowOneFreshSpec
  rawVecGrowOneGrowSpec)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowSomeSpec decodeVarintSlowSpec
  prostDecodeErrorFromSym prostErrFromCallSpec)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (SpqrFmtDeps spqrErrorFmtSpec)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (allocFmtFormatInnerU8Spec
  messageDeserializeCt1AckByteSpec messageDeserializeSpec spqrMessageDeserializeAtom)
open LibsignalBinary.Proofs.Spqr.MsgSerialize (spqrMessageSerializeSpec)
open LibsignalBinary.Proofs.Spqr.PolyBase (SpqrPolyExtDeps polyDecoderFromPbAtom
  polyDecoderIntoPbAtom polyEncoderFromPbAtom polyEncoderIntoPbAtom)
open LibsignalBinary.Proofs.Spqr.PolyEncodeBytes (encodeBytesPhysCost encodeBytesSlotsCost
  polyEncoderEncodeBytesSpec)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (PolyEncoderNextChunkMaxOk nextChunkPhysCost
  nextChunkSlotsCost nextChunkStackNeed polyEncoderNextChunkSpec polyNextChunkVal)
open LibsignalBinary.Proofs.Spqr.PolyNextChunk (PolyEncoderNextChunkBound
  polyEncoderNextChunkTag64Spec)
open LibsignalBinary.Proofs.Spqr.PolyAddChunk (addChunkBucketPhysCost addChunkBucketSlotsCost
  polyDecoderAddChunkSpec)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsg (polyDecoderDecodedMsgOnceInvSpec
  polyDecoderDecodedMsgReadySpec)
open LibsignalBinary.Proofs.Spqr.PolyCodec (polyDecoderFromPbSpec polyDecoderIntoPbSpec
  polyEncoderFromPbSpec polyEncoderFromPbTag64Spec polyEncoderIntoPbSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedSend (polyEncoderNextChunkPtrSpec sendChunkBraidSpec
  sendChunkSingleSpec)
open LibsignalBinary.Proofs.Spqr.KdfConcat (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Spqr.KdfAuthUpdate (authUpdatePhysNeed authUpdateSlotsNeed)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (SpqrKdfAuthExtDeps authNewPhysNeed authNewSlotsNeed)
open LibsignalBinary.Proofs.Spqr.KdfAuth (authMacHdrCallSpec authUpdateUniformPhysNeed
  authUpdateUniformSlotsNeed hkdfToVecCallSpec)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (vecDequeChainEpochGrowSpec)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainFromAtom chainNewAtom chainRecvKeyAtom
  dropChainAtom dropOptChainPbAtom dropSliceEpochPbAtom)
open LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase (chainFromPbSpec)
open LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop (chainIntoPbSpec)
open LibsignalBinary.Proofs.Spqr.ChainNew (chainFromSpec)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (chainAddEpochSpec)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (chainSendKeySpec)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (chainRecvKeySpec)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain (dropChainSpec)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb (dropOptChainPbSpec dropSliceEpochPbSpec)
open LibsignalBinary.Proofs.Spqr.Chain (ChainExtDeps chainFromVnCallSpec chainNewCallSpec
  chainSendKeyNoPanicSpec)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PqRatchetStatePBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec prostBytesMergeSpec
  prostDecodeVarintSpec prostSkipFieldSpec spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.ProtoDropBase (dropGluePbInnerStateAtom
  dropGluePqRatchetStatePbAtom dropGlueStatesAtom)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (bytesMergeAtom decodeVarintAtom prostErrStepPhys
  prostErrStepSlots skipFieldAtom)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (SpqrBytesFromVecDeps pqRatchetEncodeToVecAtom
  reserveStepPhys)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (pqRatchetEncodeStackNeed)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeState (pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeState (ProtoDecodeLeafDeps)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn dropGlueSpec polyDecoderIntoPbCallSpec
  polyEncoderIntoPbCallSpec statesFromPbSpec statesIntoPbSpec)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (SpqrStatesFromPbDeps V1StateAuthMaxOk)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesFromPbStackNeed)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (statesIntoPbCt1Bounded statesIntoPbPhysNeed
  statesIntoPbSlotsNeed statesIntoPbStackNeed)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (StatesRootKeyMaxOk StatesWf)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps authUpdateCallSpec
  libcruxHmacSha256CallSpec polyDecoderAddChunkCallSpec polyEncoderEncodeBytesCallSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrInitInnerAtom spqrInitInnerSpec
  spqrInitialStateSpec spqrRecvSpec statesRecvAtom statesRecvSpec)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrInitApiDeps SpqrMaxLogOffCtx authNewAtom
  authNewSpec initInnerPhysNeed initInnerSlotsNeed initInnerStackNeed initialStatePhysNeed
  initialStateSlotsNeed initialStateStackNeed)
open LibsignalBinary.Proofs.Spqr.StatesRecv (spqrStatesRecvPhysNeed spqrStatesRecvSlotsNeed
  spqrStatesRecvStackNeed statesRecvCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps recvPhysNeed recvSlotsNeed
  recvStackNeed)
open LibsignalBinary.Generated.Spqr (str1_1_offad3Atom)

@[expose] def RawVecFreshContract (pl : LinkPlacement) (sym : String) (elemSz : Nat) : Prop :=
  ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfP oldP : BitVec 64) (pa sa aSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa aSN) →
    AbiCallOk onExit (pl.symAddr sym) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfP oldP elemSz pa sa aSN)
@[expose] def RawVecGrowContract (pl : LinkPlacement) (sym : String) (elemSz : Nat) : Prop :=
  ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfP oldP : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (pa sa rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) →
    (∀ r, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oldP bs r pa sa rSN)) →
    AbiCallOk onExit (pl.symAddr sym) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfP oldP elemSz oldCap bs pa sa rSN)
@[expose] def ChunkedSendSingleContract (pl : LinkPlacement) (sym : String) (tSz fSz : Nat) : Prop :=
  ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (blk : BitVec 64 → Nat → SepProp) (TailOwn : BitVec 64 → SepProp) (selfP sretP : BitVec 64)
    (enc enc' : PolyEncoder) (chunk : Chunk) (ePre ePost : SepProp) (ncSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → Relocatable tSz TailOwn →
    (∀ bs, AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs)) →
    (∀ eP cP, eP.toNat + 0x190 ≤ 2 ^ 64 → eP.toNat % 8 = 0 → cP ≠ 0#64 → cP.toNat + 0x22 ≤ 2 ^ 64 → cP.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpec blk eP cP enc enc' chunk ePre ePost ncSN)) →
    AbiCallOk onExit (pl.symAddr sym) ctx (sendChunkSingleSpec blk tSz fSz TailOwn selfP sretP enc enc' chunk ePre ePost ncSN)
@[expose] def ChunkedSendBraidContract (pl : LinkPlacement) (sym : String) (uSz fSz : Nat) : Prop :=
  ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (blk : BitVec 64 → Nat → SepProp) (UcOwn : BitVec 64 → SepProp) (selfP sretP : BitVec 64)
    (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk) (ePre ePost : SepProp) (ncSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → Relocatable uSz UcOwn →
    (∀ bs, AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs)) →
    (∀ eP cP, eP.toNat + 0x190 ≤ 2 ^ 64 → eP.toNat % 8 = 0 → cP ≠ 0#64 → cP.toNat + 0x22 ≤ 2 ^ 64 → cP.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpec blk eP cP enc enc' chunk ePre ePost ncSN)) →
    AbiCallOk onExit (pl.symAddr sym) ctx (sendChunkBraidSpec blk uSz fSz UcOwn selfP sretP enc enc' dec chunk ePre ePost ncSN)
@[expose] def decodeStatePhysNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (l : ProtoDecodeLeafDeps onExit pl ctx m) (bsLen : Nat) : Nat :=
  let gv := Nat.max (mallocPhysCost 96) (Nat.max 1081344 (reallocPhysCost (24 * rawVecGrowOneCap l.maxVecCap)))
  let ep := Nat.max prostErrStepPhys (Nat.max l.varintPhys l.skipPhys)
  (l.bytesPhys + gv + ep + Nat.max 1081344 (reallocPhysCost (112 * rawVecGrowOneCap l.maxEpochCap))) * bsLen + 6 * ep
@[expose] def decodeStateSlotsNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (l : ProtoDecodeLeafDeps onExit pl ctx m) (bsLen : Nat) : Nat :=
  let gv := Nat.max (mallocSlotsCost 96) (Nat.max 36 (reallocSlotsCost (24 * rawVecGrowOneCap l.maxVecCap)))
  let es := Nat.max prostErrStepSlots (Nat.max l.varintSlots l.skipSlots)
  (l.bytesSlots + gv + es + 36) * bsLen + 6 * es
@[expose] def decodeStateStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (l : ProtoDecodeLeafDeps onExit pl ctx m) : Nat :=
  let lvl0 := 160 + Nat.max l.varintStack (Nat.max l.skipStack
    (Nat.max l.bytesStack (Nat.max l.freeStack (176 + Nat.max l.allocStack l.reallocStack))))
  let d96 := 96 + l.freeStack
  0x580 + Nat.max lvl0 (Nat.max d96 (Nat.max d96
    (0x330 + Nat.max (256 + (256 + lvl0)) (Nat.max d96 (Nat.max (48 + l.freeStack) d96)))))

/-- Complete `AbiCallOk` contract bundle across all 32 exported symbols of `GeneratedLean.SpqrAtoms`
plus internal `Spqr` sub-entrypoints (`init_inner`, `States::recv`, `Message::deserialize`,
`PqRatchetState::encode_to_vec`, `Authenticator::new`, `Chain`, `prost` varint/bytes, and drops). -/
structure SpqrFullContracts (pl : LinkPlacement) : Prop where
  placement : SpqrFullPlacement pl
  decode_varint_slow_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (oP sP dP : BitVec 64) (dqO dqD : Dfrac) (bs : List (BitVec 8)) (eSN : Nat) (ePre : SepProp) (ePost : List (BitVec 8) → BitVec 64 → SepProp),
    (ctx ⊢ SpqrFullLoadedCtx pl) →
    (∀ kp kb, AbiCallOk onExit (pl.symAddr prostDecodeErrorFromSym) ctx (prostErrFromCallSpec kp kb eSN ePre ePost)) →
    AbiCallOk onExit (pl.symAddr spqrDecodeVarintSlowSym) ctx (decodeVarintSlowSpec oP sP dP dqO dqD bs eSN ePre ePost)
  decode_varint_slow_some_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (oP sP dP : BitVec 64) (dqO dqD : Dfrac) (bs : List (BitVec 8)) (val : BitVec 64) (k : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr spqrDecodeVarintSlowSym) ctx (decodeVarintSlowSomeSpec oP sP dP dqO dqD bs val k)
  grow_one_gf16_fresh_ok : RawVecFreshContract pl spqrGrowOneGf16Sym 2
  grow_one_gf16_grow_ok : RawVecGrowContract pl spqrGrowOneGf16Sym 2
  grow_one_pt_fresh_ok : RawVecFreshContract pl spqrGrowOnePtSym 4
  grow_one_pt_grow_ok : RawVecGrowContract pl spqrGrowOnePtSym 4
  grow_one_ptslice_fresh_ok : RawVecFreshContract pl spqrGrowOnePtSliceSym 16
  grow_one_ptslice_grow_ok : RawVecGrowContract pl spqrGrowOnePtSliceSym 16
  grow_one_poly_fresh_ok : RawVecFreshContract pl spqrGrowOnePolySym 24
  grow_one_poly_grow_ok : RawVecGrowContract pl spqrGrowOnePolySym 24
  grow_one_chain_epoch_fresh_ok : RawVecFreshContract pl spqrGrowOneChainEpochSym 112
  grow_one_chain_epoch_grow_ok : RawVecGrowContract pl spqrGrowOneChainEpochSym 112
  vec_deque_chain_epoch_grow_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hdrP : BitVec 64) (oldCap : Nat) (links : List ChainEpoch) (pa sa aSN rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
    (∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block a s aSN)) →
    (∀ oP cB oR a s, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oP cB oR a s rSN)) →
    (∀ sB, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full sB)) →
    (∀ dB sB, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dB sB)) →
    AbiCallOk onExit (pl.symAddr spqrVecDequeChainEpochGrowSym) ctx (vecDequeChainEpochGrowSpec m.Heap m.Block hdrP oldCap links pa sa aSN rSN)
  mk_cpu_init_deps : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwVal : BitVec 64) (hwSN : Nat) (hwPre hwPost : SepProp),
    (ctx ⊢ SpqrFullLoadedCtx pl) →
    (ctx ⊢ CodeAtomLoaded rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl) →
    AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx (aarch64Cas4AcqSpec lseAddr dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE) →
    AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx (aarch64Swp4RelSpec lseAddr dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_RUNNING) →
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCallSpec hwVal hwSN hwPre hwPost) →
    (LibsignalBinary.Proofs.Spqr.CpuCheck.accelFlagByte hwVal = 1#8 → ctx ⊢ AtomSep.cpuPmull) →
    SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag hwVal hwSN hwPre hwPost
  use_accelerated_once_call_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (clP optP lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwVal : BitVec 64) (hwSN : Nat) (hwPre hwPost : SepProp),
    SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag hwVal hwSN hwPre hwPost →
    AbiCallOk onExit (pl.symAddr onceCallSym) ctx (spqrOnceCallInitSpec pl clP optP lseAddr dqLse lseFlag hwVal hwSN hwPre hwPost)
  once_call_unpacked_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (clP optP lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwVal : BitVec 64) (hwSN : Nat) (hwPre hwPost : SepProp),
    SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag hwVal hwSN hwPre hwPost →
    AbiCallOk onExit (pl.symAddr onceCallSym) ctx (spqrOnceCallUnpackedSpec pl clP optP lseAddr dqLse lseFlag hwVal hwSN hwPre hwPost)
  hkdf_to_vec_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {aSN azSN dSN cSN : Nat}
    (saltP ikmP infoP sretP : BitVec 64) (dqS dqI dqN : Dfrac) (salt ikm info : List (BitVec 8)) (okmLen pa sa pn sln sn : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (ctx ⊢ SpqrExtRoCtx pl) → SpqrKdfAuthExtDeps F onExit pl ctx m aSN azSN dSN cSN →
    optAllocPhysCost okmLen ≤ pn → optAllocSlotsCost okmLen ≤ sln → 1232 + azSN + cSN ≤ sn →
    AbiCallOk onExit (pl.symAddr spqrHkdfToVecSym) ctx (hkdfToVecCallSpec F m.Heap m.Block saltP ikmP infoP sretP dqS dqI dqN salt ikm info okmLen pa sa pn sln sn)
  auth_update_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {aSN azSN dSN cSN : Nat}
    (selfP kP : BitVec 64) (dqK : Dfrac) (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8)) (pa sa pn sln sn : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (ctx ⊢ SpqrExtRoCtx pl) → SpqrKdfAuthExtDeps F onExit pl ctx m aSN azSN dSN cSN →
    authUpdatePhysNeed (auth.rootKey.length + k.length) ≤ pn → authUpdateSlotsNeed (auth.rootKey.length + k.length) ≤ sln → 1392 + aSN + azSN + cSN + dSN ≤ sn →
    AbiCallOk onExit (pl.symAddr spqrAuthUpdateSym) ctx (authUpdateCallSpec F m.Heap m.Block selfP kP dqK auth ep k pa sa pn sln sn)
  auth_update_uniform_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {aSN azSN dSN cSN updSN : Nat}
    (selfP kP : BitVec 64) (dqK : Dfrac) (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8)) (pa sa : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (ctx ⊢ SpqrExtRoCtx pl) → SpqrKdfAuthExtDeps F onExit pl ctx m aSN azSN dSN cSN → 1392 + aSN + azSN + cSN + dSN ≤ updSN →
    AbiCallOk onExit (pl.symAddr spqrAuthUpdateSym) ctx (authUpdateCallSpec F m.Heap m.Block selfP kP dqK auth ep k pa sa (authUpdateUniformPhysNeed auth) authUpdateUniformSlotsNeed updSN)
  auth_mac_hdr_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {aSN azSN dSN cSN hmacPN hmacSlN hmacSN : Nat}
    (selfP hdrP sretP : BitVec 64) (dqS dqH : Dfrac) (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8)) (pa sa pn sln sn : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (ctx ⊢ SpqrExtRoCtx pl) → SpqrKdfAuthExtDeps F onExit pl ctx m aSN azSN dSN cSN →
    mallocPhysCost (41 + hdr.length) + hmacPN ≤ pn → mallocSlotsCost (41 + hdr.length) + hmacSlN ≤ sln → 208 + aSN + hmacSN + dSN ≤ sn →
    (∀ kP dP pa0 sa0, AbiCallOk onExit (pl.symAddr extLibcruxHmacSym) ctx
      (libcruxHmacSha256CallSpec F m.Heap m.Block sretP kP dP dqS .full auth.macKey (Authenticator.hdrLabel ++ CryptoGames.HMAC.toBEBytes 8 ep ++ hdr) pa0 sa0 hmacPN hmacSlN hmacSN)) →
    AbiCallOk onExit (pl.symAddr spqrAuthMacHdrSym) ctx (authMacHdrCallSpec F m.Heap m.Block selfP hdrP sretP dqS dqH auth ep hdr mac pa sa pn sln sn)
  auth_new_for_init_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {aSN azSN dSN cSN updSN newSN : Nat}
    (outP vecP : BitVec 64) (rk : List (BitVec 8)) (pa sa : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (ctx ⊢ SpqrExtRoCtx pl) → SpqrKdfAuthExtDeps F onExit pl ctx m aSN azSN dSN cSN →
    (∀ p s, m.Heap p s ⊢ ⌜p ≤ MAX_HEAP_PHYS_INIT⌝) → 1392 + aSN + azSN + cSN + dSN ≤ updSN → 96 + Nat.max azSN (Nat.max updSN dSN) ≤ newSN →
    outP ≠ 0#64 → outP.toNat % 8 = 0 → outP.toNat + 48 ≤ 2 ^ 64 → vecP ≠ 0#64 → vecP.toNat % 8 = 0 → vecP.toNat + 24 ≤ 2 ^ 64 →
    AbiCallOk onExit (pl.atomAddr authNewAtom.id) ctx (authNewSpec F m.Heap m.Block outP vecP rk pa sa (authNewPhysNeed rk) (authNewSlotsNeed rk) newSN)
  poly_encode_bytes_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretP msgP : BitVec 64) (dqM : Dfrac) (msg : List (BitVec 8)) (pa sa aSN dSN rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx (polyEncoderEncodeBytesSpec m.Heap m.Block sretP msgP dqM msg pa sa aSN)
  poly_encode_bytes_call_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretP msgP : BitVec 64) (dqM : Dfrac) (msg : List (BitVec 8))
    (res : Except EncodingError PolyEncoder) (pa sa pn sln sn aSN dSN rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    encodeBytesPhysCost msg.length ≤ pn → encodeBytesSlotsCost msg.length ≤ sln → 0x230 + aSN ≤ sn →
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx (polyEncoderEncodeBytesCallSpec m.Heap m.Block sretP msgP dqM msg res pa sa pn sln sn)
  poly_next_chunk_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfP sretP : BitVec 64) (enc : PolyEncoder) (pa sa aSN dSN rSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwSN : Nat) (hwInv : SepProp),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwSN hwInv hwInv → PolyEncoderNextChunkBound enc pa →
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx (polyEncoderNextChunkSpec m selfP sretP enc pa sa aSN dSN rSN lseAddr dqLse lseFlag hwSN hwInv)
  poly_next_chunk_chunked_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfP sretP : BitVec 64) (enc : PolyEncoder) (pa sa aSN dSN rSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwSN : Nat) (hwInv : SepProp),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwSN hwInv hwInv →
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkPtrSpec m.Block selfP sretP enc (polyNextChunkVal enc).1 (polyNextChunkVal enc).2
        (⌜PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc pa ∧ nextChunkPhysCost enc ≤ pa ∧ nextChunkSlotsCost enc ≤ sa⌝ ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwInv ∗ m.Heap pa sa)
        (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwInv ∗ m.Heap (pa - nextChunkPhysCost enc) (sa - nextChunkSlotsCost enc))
        (nextChunkStackNeed aSN dSN rSN hwSN))
  poly_next_chunk_tag64_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfP sretP : BitVec 64) (enc : PolyEncoder) (pa sa aSN dSN rSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwSN : Nat) (hwInv : SepProp),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwSN hwInv hwInv →
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx (polyEncoderNextChunkTag64Spec m selfP sretP enc pa sa aSN dSN rSN lseAddr dqLse lseFlag hwSN hwInv)
  poly_add_chunk_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfP chunkP : BitVec 64) (dqC : Dfrac) (dec : PolyDecoder) (chunk : Chunk) (pa sa aSN dSN rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderAddChunkSym) ctx (polyDecoderAddChunkSpec m.Heap m.Block selfP chunkP dqC dec chunk pa sa aSN rSN)
  poly_add_chunk_call_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfP chunkP : BitVec 64) (dqC : Dfrac) (dec dec' : PolyDecoder) (chunk : Chunk) (pa sa pn sln sn aSN dSN rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    16 * addChunkBucketPhysCost ≤ pn → 16 * addChunkBucketSlotsCost ≤ sln → 0x60 + (112 + Nat.max aSN rSN) ≤ sn →
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderAddChunkSym) ctx (polyDecoderAddChunkCallSpec m.Heap m.Block selfP chunkP dqC dec dec' chunk pa sa pn sln sn)
  poly_decoded_msg_ready_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfP sretP : BitVec 64) (dqD : Dfrac) (dec : PolyDecoder) (optM : Option (List (BitVec 8))) (pa sa aSN dSN rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx (polyDecoderDecodedMsgReadySpec m selfP sretP dqD dec optM pa sa aSN dSN rSN)
  poly_decoded_msg_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfP sretP : BitVec 64) (dqD : Dfrac) (dec : PolyDecoder) (optM : Option (List (BitVec 8))) (pa sa aSN dSN rSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwSN : Nat) (hwInv : SepProp),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwSN hwInv hwInv →
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx (polyDecoderDecodedMsgOnceInvSpec m selfP sretP dqD dec optM pa sa aSN dSN rSN lseAddr dqLse lseFlag hwSN hwInv)
  poly_encoder_into_pb_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outP selfP : BitVec 64) (enc : PolyEncoder) (pa sa aSN dSN rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx (polyEncoderIntoPbSpec m outP selfP enc pa sa aSN dSN)
  poly_decoder_into_pb_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outP selfP : BitVec 64) (dec : PolyDecoder) (pa sa aSN dSN rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx (polyDecoderIntoPbSpec m outP selfP dec pa sa aSN dSN)
  poly_encoder_from_pb_tag64_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretP pbP : BitVec 64) (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder) (pa sa aSN dSN rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx (polyEncoderFromPbTag64Spec m.Heap m.Block sretP pbP pb res pa sa aSN dSN)
  poly_encoder_from_pb_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretP pbP : BitVec 64) (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder) (pa sa aSN dSN rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx (polyEncoderFromPbSpec m.Heap m.Block sretP pbP pb res pa sa aSN dSN)
  poly_decoder_from_pb_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretP pbP : BitVec 64) (pb : ProtoPolynomialDecoder) (res : Except PolynomialError PolyDecoder) (pa sa aSN dSN rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN →
    AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx (polyDecoderFromPbSpec m.Heap m.Block sretP pbP pb res pa sa aSN dSN)
  keys_sampled_send_hdr_chunk_ok : ChunkedSendSingleContract pl spqrKeysSampledSendHdrChunkSym 0x68 0x3b0
  ct1_recv_send_ek_chunk_ok : ChunkedSendSingleContract pl spqrCt1RecvSendEkChunkSym 0x68 0x3b0
  header_sent_send_ek_chunk_ok : ChunkedSendBraidContract pl spqrHeaderSentSendEkChunkSym 0x50 0x530
  ct1_sampled_send_ct1_chunk_ok : ChunkedSendBraidContract pl spqrCt1SampledSendCt1ChunkSym 0x80 0x560
  ek_recv_ct1_sampled_send_ct1_chunk_ok : ChunkedSendSingleContract pl spqrEkRecvCt1SampledSendCt1ChunkSym 0x80 0x3c0
  ct2_sampled_send_ct2_chunk_ok : ChunkedSendSingleContract pl spqrCt2SampledSendCt2ChunkSym 0x38 0x380
  chain_from_pb_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pbP sretP : BitVec 64) (pb : ChainPB) (pa sa fs : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s fs)) →
    AbiCallOk onExit (pl.symAddr spqrChainFromPbSym) ctx (chainFromPbSpec m.Heap m.Block pbP sretP pb pa sa fs)
  chain_into_pb_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfP sretP : BitVec 64) (ch : Chain) (pa sa as_ fs : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
    (∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block a s as_)) →
    (∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s fs)) →
    AbiCallOk onExit (pl.symAddr spqrChainIntoPbSym) ctx (chainIntoPbSpec m.Heap m.Block selfP sretP ch pa sa as_ fs)
  chain_from_vn_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaCompress) (m : MallocngIface onExit pl) (dqVn : Dfrac) (vnP sretP : BitVec 64) (vn : VersionNegotiationPB) (pa sa : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → ChainExtDeps onExit pl ctx F m cs hs as_ rs fs →
    AbiCallOk onExit (pl.symAddr spqrChainFromVnSym) ctx (chainFromVnCallSpec F m.Heap m.Block dqVn vnP sretP vn pa sa hs as_ rs)
  chain_add_epoch_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaCompress) (m : MallocngIface onExit pl) (selfP esP : BitVec 64) (ch : Chain) (es : EpochSecret) (pa sa : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → ChainExtDeps onExit pl ctx F m cs hs as_ rs fs → 80 ≤ hs + fs →
    AbiCallOk onExit (pl.symAddr spqrChainAddEpochSym) ctx (chainAddEpochSpec F m.Heap m.Block selfP esP ch es pa sa hs as_ rs fs)
  chain_send_key_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaCompress) (m : MallocngIface onExit pl) (selfP sretP : BitVec 64) (ch : Chain) (ep : BitVec 64) (pa sa : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → ChainExtDeps onExit pl ctx F m cs hs as_ rs fs →
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx (chainSendKeySpec F m.Heap m.Block selfP sretP ch ep pa sa cs hs as_ fs)
  chain_send_key_nopanic_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaCompress) (m : MallocngIface onExit pl) (selfP sretP : BitVec 64) (ch : Chain) (ep : BitVec 64) (pa sa : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → ChainExtDeps onExit pl ctx F m cs hs as_ rs fs →
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx (chainSendKeyNoPanicSpec F m.Heap m.Block selfP sretP ch ep pa sa cs hs as_ fs)
  chain_new_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaCompress) (m : MallocngIface onExit pl) (dqI : Dfrac) (sretP ikmP : BitVec 64)
    (ikm : List (BitVec 8)) (dir : Direction) (cp : ChainParamsPB) (pa sa : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → ChainExtDeps onExit pl ctx F m cs hs as_ rs fs →
    AbiCallOk onExit (pl.atomAddr chainNewAtom.id) ctx (chainNewCallSpec F m.Heap m.Block dqI sretP ikmP ikm dir cp pa sa hs as_ rs)
  chain_from_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaCompress) (m : MallocngIface onExit pl) (dqVn : Dfrac) (sretP optPbP vnP : BitVec 64)
    (optPb : Option ChainPB) (optVn : Option VersionNegotiationPB) (pa sa : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → ChainExtDeps onExit pl ctx F m cs hs as_ rs fs →
    AbiCallOk onExit (pl.atomAddr chainFromAtom.id) ctx (chainFromSpec F m.Heap m.Block dqVn sretP optPbP vnP optPb optVn pa sa hs as_ rs fs)
  chain_recv_key_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {cs hs as_ rs fs : Nat} (F : ShaCompress) (m : MallocngIface onExit pl) (sretP selfP : BitVec 64) (ch : Chain) (ep : BitVec 64) (idx : BitVec 32) (pa sa : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → ChainExtDeps onExit pl ctx F m cs hs as_ rs fs →
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx (chainRecvKeySpec F m.Heap m.Block sretP selfP ch ep idx pa sa cs hs as_ rs fs)
  drop_chain_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (ch : Chain) (pa sa fs : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s fs)) →
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx (dropChainSpec m.Heap m.Block ptr ch pa sa fs)
  drop_opt_chain_pb_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (opt : Option ChainPB) (pa sa fs : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s fs)) →
    AbiCallOk onExit (pl.atomAddr dropOptChainPbAtom.id) ctx (dropOptChainPbSpec m.Heap m.Block ptr opt pa sa fs)
  drop_slice_epoch_pb_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (baseP : BitVec 64) (es : List ChainEpochPB) (pa sa fs : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s fs)) →
    AbiCallOk onExit (pl.atomAddr dropSliceEpochPbAtom.id) ctx (dropSliceEpochPbSpec m.Heap m.Block baseP es pa sa fs)
  message_serialize_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (msgP sretP : BitVec 64) (dqM : Dfrac) (msg : Message spqrPolyApi) (idx : BitVec 32) (pa sa aSN rSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
    (∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block a s aSN)) →
    (∀ oP cB oR a s, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oP cB oR a s rSN)) →
    AbiCallOk onExit (pl.symAddr spqrMessageSerializeSym) ctx (spqrMessageSerializeSpec m.Heap m.Block msgP sretP dqM msg idx pa sa aSN rSN)
  message_deserialize_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outP remP : BitVec 64) (dqR : Dfrac) (ep : Epoch) (rem : List (BitVec 8)) (pa sa fmtPN fmtSN fmtStN dSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) →
    (∀ aP vP srP val a s, AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id) aP vP srP .full val a s fmtPN fmtSN fmtStN)) →
    (∀ fP cap a s, AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block fP cap a s dSN)) →
    AbiCallOk onExit (pl.atomAddr spqrMessageDeserializeAtom.id) ctx (messageDeserializeSpec m.Heap outP remP dqR ep rem pa sa fmtPN fmtSN (144 + Nat.max fmtStN dSN))
  message_deserialize_ct1AckByte_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outP remP : BitVec 64) (dqR : Dfrac) (ep : Epoch) (rem : List (BitVec 8)) (pa sa fmtPN fmtSN fmtStN dSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) →
    (∀ aP vP srP val a s, AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id) aP vP srP .full val a s fmtPN fmtSN fmtStN)) →
    (∀ fP cap a s, AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block fP cap a s dSN)) →
    AbiCallOk onExit (pl.atomAddr spqrMessageDeserializeAtom.id) ctx (messageDeserializeCt1AckByteSpec m.Heap outP remP dqR ep rem pa sa fmtPN fmtSN (144 + Nat.max fmtStN dSN))
  error_fmt_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : SpqrFmtDeps onExit pl ctx vt) (selfP : BitVec 64) (dq : Dfrac) (err : Error)
    (fmtP dataP : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ),
    (ctx ⊢ SpqrFullLoadedCtx pl) → AbiCallOk onExit (pl.symAddr spqrErrorFmtSym) ctx (spqrErrorFmtSpec vt deps selfP dq err fmtP dataP fdq flags prec s)
  prost_decode_varint_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (blk : BitVec 64 → Nat → SepProp) (bPP sP dP : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa aSN : Nat),
    bs.length < 2 ^ 64 → (ctx ⊢ SpqrFullLoadedCtx pl) →
    (∀ kP kB a s, AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx (prostDecodeErrorFromSpec heap blk kP .full kB a s aSN)) →
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx (prostDecodeVarintSpec heap blk bPP sP dP dq bs pa sa (mallocPhysCost 72) (mallocSlotsCost 72) (160 + aSN))
  prost_skip_field_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (blk : BitVec 64 → Nat → SepProp) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bPP sP dP : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa aSN : Nat),
    bs.length < 2 ^ 64 → (ctx ⊢ SpqrFullLoadedCtx pl) →
    (∀ kP kB a s, AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx (prostDecodeErrorFromSpec heap blk kP .full kB a s aSN)) →
    AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx (prostSkipFieldSpec heap blk wt tag depth bPP sP dP dq bs pa sa (mallocPhysCost 72) (mallocSlotsCost 72) (96 * (depth + 1) + 160 + aSN))
  prost_bytes_merge_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vtE fnE vtEv fnEv : BitVec 64) (fSN dSN aSN : Nat),
    SpqrBytesFromVecDeps onExit pl ctx m.Heap m.Block vtE fnE vtEv fnEv fSN dSN →
    ∀ (wt : WireType) (vecP bPP sP dP : BitVec 64) (dq : Dfrac) (oldBs bs : List (BitVec 8)) (pa sa : Nat),
    max 72 (2 * bs.length) ≤ MAX_MALLOC_REQ → (ctx ⊢ SpqrFullLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
    (∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block a s aSN)) →
    (∀ oP cB oR a s, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oP cB oR a s aSN)) →
    (∀ dqS sB, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqS sB)) →
    (∀ kP kB a s, AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx (prostDecodeErrorFromSpec m.Heap m.Block kP .full kB a s aSN)) →
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeSpec m.Heap m.Block wt vecP bPP sP dP dq oldBs bs pa sa (2 * reserveStepPhys (max 72 (2 * bs.length))) 72 (224 + max (160 + aSN) (max fSN dSN)))
  decode_state_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} (leaves : ProtoDecodeLeafDeps onExit pl ctx m)
    (vecP sretP : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa pn sln sn : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (ctx ⊢ SpqrExtRoCtx pl) → (ctx ⊢ ProstCodeCtx pl) → (ctx ⊢ CodeAtomLoaded memcpyAtom pl) →
    bs.length ≤ leaves.maxWireLen → decodeStatePhysNeed leaves bs.length ≤ pn → decodeStateSlotsNeed leaves bs.length ≤ sln → decodeStateStackNeed leaves ≤ sn →
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx (spqrDecodeStateSpec m.Heap m.Block vecP sretP dq bs pa sa pn sln sn)
  pq_ratchet_encode_to_vec_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outP selfP : BitVec 64) (dq : Dfrac) (st : PqRatchetState) (pa sa aSN pn sln sn : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (ctx ⊢ CodeAtomLoaded memcpyAtom pl) →
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa aSN) →
    ((encodeState st).length ≤ MAX_MALLOC_REQ ∨ pa ≤ MAX_MALLOC_REQ) →
    pqRatchetEncodePhysNeed st ≤ pn → pqRatchetEncodeSlotsNeed st ≤ sln → pqRatchetEncodeStackNeed aSN ≤ sn →
    AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx (pqRatchetEncodeToVecSpec m.Heap m.Block outP selfP dq st pa sa pn sln sn)
  drop_states_ok : ∀ {F : ShaCompress} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F)) (pa sa dSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s dSN)) →
    AbiCallOk onExit (pl.atomAddr dropGlueStatesAtom.id) ctx (dropGlueSpec m.Heap ptr 0x3a0 (StatesOwn m.Block ptr .full st) pa sa (64 + dSN))
  drop_pq_ratchet_state_pb_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (st : PqRatchetState) (pa sa dSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s dSN)) →
    AbiCallOk onExit (pl.atomAddr dropGluePqRatchetStatePbAtom.id) ctx (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) pa sa (96 + dSN))
  drop_v1_state_pb_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (pb : V1State) (pa sa dSN : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s dSN)) →
    AbiCallOk onExit (pl.atomAddr dropGluePbInnerStateAtom.id) ctx (dropGlueSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full pb) pa sa (96 + dSN))
  states_from_pb_ok : ∀ {F : ShaCompress} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pbP sretP : BitVec 64) (pb : V1State) (pa sa pn sln sn : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (V1StateAuthMaxOk pb ∨ pa ≤ MAX_MALLOC_REQ) →
    statesFromPbPhysNeed deps pb ≤ pn → statesFromPbSlotsNeed deps pb ≤ sln → statesFromPbStackNeed deps ≤ sn →
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx (statesFromPbSpec F m.Heap m.Block pbP sretP pb pa sa pn sln sn)
  states_into_pb_ok : ∀ {F : ShaCompress} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (encP : PolyEncoder → Nat) (encS : PolyEncoder → Nat)
    (decP : PolyDecoder → Nat) (decS : PolyDecoder → Nat) (encSN decSN aSN dSN : Nat)
    (selfP sretP : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F)) (pa sa pn sln sn : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → statesIntoPbCt1Bounded st →
    statesIntoPbPhysNeed encP decP st ≤ pn → statesIntoPbSlotsNeed encS decS st ≤ sln → statesIntoPbStackNeed encSN decSN aSN dSN ≤ sn →
    (∀ bs, AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs)) →
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
    (∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block a s aSN)) →
    (∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block p r a s dSN)) →
    (∀ oP sP enc a s, oP.toNat + 0x38 ≤ 2 ^ 64 → oP.toNat % 8 = 0 → sP.toNat + 0x190 ≤ 2 ^ 64 → sP.toNat % 8 = 0 →
      AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx (polyEncoderIntoPbCallSpec m.Heap m.Block oP sP enc a s (encP enc) (encS enc) encSN)) →
    (∀ oP sP dec a s, oP.toNat + 0x28 ≤ 2 ^ 64 → oP.toNat % 8 = 0 → sP.toNat + 0x190 ≤ 2 ^ 64 → sP.toNat % 8 = 0 →
      AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx (polyDecoderIntoPbCallSpec m.Heap m.Block oP sP dec a s (decP dec) (decS dec) decSN)) →
    AbiCallOk onExit (pl.symAddr spqrStatesIntoPbSym) ctx (statesIntoPbSpec m.Heap m.Block selfP sretP st pa sa pn sln sn)
  initial_state_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (deps : SpqrInitApiDeps F onExit pl ctx m)
    (paramsP authP sretP : BitVec 64) (dqP dqK : Dfrac) (params : Params) (extraPre : SepProp) (pa sa : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (ctx ⊢ SpqrMaxLogOffCtx pl) → (params.authKey.length ≤ MAX_MALLOC_REQ ∨ pa ≤ MAX_MALLOC_REQ) →
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (spqrInitialStateSpec F K m.Heap m.Block paramsP authP sretP dqP dqK params extraPre extraPre pa sa
        (initialStatePhysNeed F K deps.authNewPhys deps.intoPbPhys deps.encPhys params)
        (initialStateSlotsNeed F K deps.authNewSlots deps.intoPbSlots deps.encSlots params)
        (initialStateStackNeed deps.allocSN deps.authNewSN deps.intoPbSN deps.encSN deps.dropPqSN))
  init_inner_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (deps : SpqrInitApiDeps F onExit pl ctx m)
    (outP authP : BitVec 64) (dqK : Dfrac) (v : Version) (d : Direction) (ak : List (BitVec 8)) (extraPre : SepProp) (pa sa : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (ak.length ≤ MAX_MALLOC_REQ ∨ pa ≤ MAX_MALLOC_REQ) →
    AbiCallOk onExit (pl.atomAddr spqrInitInnerAtom.id) ctx
      (spqrInitInnerSpec F K m.Heap m.Block outP authP dqK v d ak extraPre extraPre pa sa
        (initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys v d ak)
        (initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots v d ak)
        (initInnerStackNeed deps.allocSN deps.authNewSN deps.intoPbSN))
  states_recv_ok : ∀ {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outP selfP msgP : BitVec 64) (dqM : Dfrac) (st : States spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (pa sa : Nat) (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl),
    (ctx ⊢ SpqrMaxLogOffCtx pl) → StatesWf st → (StatesRootKeyMaxOk st ∨ pa ≤ MAX_MALLOC_REQ) →
    (∀ s b, st = .ekReceivedCt1Sampled s → msg.payload ≠ .ct1Ack b) →
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outP selfP msgP dqM st msg emp emp pa sa
        (spqrStatesRecvPhysNeed placement.recv (spqrLoaded_to_recvCodeCtx hctx hro) deps st)
        (spqrStatesRecvSlotsNeed placement.recv (spqrLoaded_to_recvCodeCtx hctx hro) deps st)
        (spqrStatesRecvStackNeed placement.recv (spqrLoaded_to_recvCodeCtx hctx hro) deps))
  states_recv_ct1AckByte_ok : ∀ {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outP selfP msgP : BitVec 64) (dqM : Dfrac) (st : States spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (pa sa : Nat) (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl),
    (ctx ⊢ SpqrMaxLogOffCtx pl) → StatesWf st → (StatesRootKeyMaxOk st ∨ pa ≤ MAX_MALLOC_REQ) →
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvCt1AckByteSpec F K m.Heap m.Block outP selfP msgP dqM st msg emp emp pa sa
        (spqrStatesRecvPhysNeed placement.recv (spqrLoaded_to_recvCodeCtx hctx hro) deps st)
        (spqrStatesRecvSlotsNeed placement.recv (spqrLoaded_to_recvCodeCtx hctx hro) deps st)
        (spqrStatesRecvStackNeed placement.recv (spqrLoaded_to_recvCodeCtx hctx hro) deps))
  recv_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (stP msgP sretP : BitVec 64) (dqS dqM : Dfrac) (stBs msgBs : List (BitVec 8)) (extraPre : SepProp) (pa sa : Nat),
    (ctx ⊢ SpqrFullLoadedCtx pl) → (ctx ⊢ SpqrExtRoCtx pl) → (ctx ⊢ SpqrMaxLogOffCtx pl) →
    stBs.length < 2 ^ 32 → pa ≤ MAX_MALLOC_REQ →
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec F K m.Heap m.Block stP msgP sretP dqS dqM stBs msgBs extraPre extraPre pa sa
        (recvPhysNeed d stBs msgBs) (recvSlotsNeed d stBs msgBs) (recvStackNeed d))

end LibsignalBinary.Proofs.Spqr.BundleSpec
