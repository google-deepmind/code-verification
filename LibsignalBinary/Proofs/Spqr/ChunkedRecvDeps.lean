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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Kdf
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Chunked Receive & `States::recv` External Dependency Bundle (`ChunkedRecvDeps`)

Defines external crypto and sibling `AbiSpec` contracts together with `SpqrRecvDeps` and
reusable `dealloc` / `do_reserve` adapters in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_mono_left sepConj_mono_right sepExists_intro pure_sepConj_intro_left bupd_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustAllocZeroedSym rustDeallocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec rdlReallocGrowSpec
  doReserveFreshSpec doReserveGrowSpec
)
open CryptoGames.HMAC (hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk Point Poly SortedSetPt
  PolyEncoder PolyDecoder EncodingError Authenticator MlKem
  isNonZero hkdfMaxOkmLen hkdfToSliceUnchecked spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym spqrAuthUpdateSym spqrPolyEncoderEncodeBytesSym
  spqrPolyDecoderAddChunkSym spqrPolyDecoderDecodedMsgSym
  extLibcruxHmacSym extMlKemValidatePkSym extMlKemEncaps2Sym extMlKemDecapsSym
  SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn ChunkOwn
  PointSliceOwn PolySliceOwn SortedSetSliceOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf PolyEncoderEncodeResOwn)
open LibsignalBinary.Proofs.Spqr.RawVecBase (
  spqrDoReserveAtom spqrFinishGrowAtom
  spqr_do_reserve_fresh_atom_ok spqr_do_reserve_grow_atom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf optAllocPhysCost optAllocSlotsCost
  sliceConcatAtom isNonZeroAtom hkdfToSliceAtom
  dropGluePoly16Atom dropGlueSortedSet16Atom
  dropGlueChunkedCt2SampledAtom dropGlueChunkedEkRecvCt1SampledAtom
  dropGlueChunkedHeaderSentAtom dropGlueChunkedCt1RecvAtom dropGlueChunkedEkSentCt1RecvAtom
)

/-! ## 3. External Crypto & Sibling `AbiSpec` Contracts (`SpqrRecvDeps`) -/

/-- `spqr::util::is_non_zero(value @ w0) -> u8` (`isNonZeroAtom`). -/
@[expose] def isNonZeroCallSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = (isNonZero (rb.x0.truncate 8)).zeroExtend 64⌝

@[simp] theorem isNonZeroCallSpec_frameX16 : isNonZeroCallSpec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem isNonZeroCallSpec_frameX30 : isNonZeroCallSpec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 2-slice `<[&[u8]] as Concat<u8>>::concat` (`sliceConcatAtom`, matching `KdfConcat.sliceConcat2Spec`). -/
@[expose] def sliceConcat2CallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let tot := s0.length + s1.length
    ⌜rb.x0 = sret ∧ rb.x1 = slicesPtr ∧ rb.x2 = 2#64 ∧
      sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 32 ≤ 2 ^ 64 ∧
      p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
      tot ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost tot ≤ physAvail ∧ optAllocSlotsCost tot ≤ slotsAvail⌝ ∗
    ptsToUninit sret 24 ∗
    ptsToU64 slicesPtr dqArr p0 ∗
    ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗
    ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let tot := s0.length + s1.length
    SpqrByteVecOwn block sret .full (s0 ++ s1) ∗
    ptsToU64 slicesPtr dqArr p0 ∗
    ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗
    ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗
    heap (physAvail - optAllocPhysCost tot) (slotsAvail - optAllocSlotsCost tot)

@[simp] theorem sliceConcat2CallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sret slicesPtr p0 p1 : BitVec 64)
    (dqArr dq0 dq1 : Dfrac) (s0 s1 : List (BitVec 8)) (pa sa sn : Nat) :
    (sliceConcat2CallSpec heap block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sliceConcat2CallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sret slicesPtr p0 p1 : BitVec 64)
    (dqArr dq0 dq1 : Dfrac) (s0 s1 : List (BitVec 8)) (pa sa sn : Nat) :
    (sliceConcat2CallSpec heap block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 3-slice `<[&[u8]] as Concat<u8>>::concat` (`sliceConcatAtom`, matching `KdfConcat3.sliceConcat3Spec`). -/
@[expose] def sliceConcat3CallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let tot := s0.length + s1.length + s2.length
    ⌜rb.x0 = sret ∧ rb.x1 = slicesPtr ∧ rb.x2 = 3#64 ∧
      sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
      p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
      p2.toNat + s2.length ≤ 2 ^ 64 ∧
      tot ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost tot ≤ physAvail ∧ optAllocSlotsCost tot ≤ slotsAvail⌝ ∗
    ptsToUninit sret 24 ∗
    ptsToU64 slicesPtr dqArr p0 ∗
    ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗
    ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗
    ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let tot := s0.length + s1.length + s2.length
    SpqrByteVecOwn block sret .full (s0 ++ s1 ++ s2) ∗
    ptsToU64 slicesPtr dqArr p0 ∗
    ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗
    ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗
    ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    heap (physAvail - optAllocPhysCost tot) (slotsAvail - optAllocSlotsCost tot)

@[simp] theorem sliceConcat3CallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sret slicesPtr p0 p1 p2 : BitVec 64)
    (dqArr dq0 dq1 dq2 : Dfrac) (s0 s1 s2 : List (BitVec 8)) (pa sa sn : Nat) :
    (sliceConcat3CallSpec heap block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sliceConcat3CallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sret slicesPtr p0 p1 p2 : BitVec 64)
    (dqArr dq0 dq1 dq2 : Dfrac) (s0 s1 s2 : List (BitVec 8)) (pa sa sn : Nat) :
    (sliceConcat3CallSpec heap block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `spqr::kdf::hkdf_to_slice(salt @ x0/x1, ikm @ x2/x3, info @ x4/x5, okm @ x6/x7)`
(`hkdfToSliceAtom`). -/
@[expose] def hkdfToSliceCallSpec (F : ShaCompress) (shaInv : SepProp) (stackNeed : Nat)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = saltPtr ∧ rb.x1 = BitVec.ofNat 64 salt.length ∧
      rb.x2 = ikmPtr ∧ rb.x3 = BitVec.ofNat 64 ikm.length ∧
      rb.x4 = infoPtr ∧ rb.x5 = BitVec.ofNat 64 info.length ∧
      rb.x6 = okmPtr ∧ rb.x7 = BitVec.ofNat 64 okmLen ∧
      salt.length < 2 ^ 61 ∧ ikm.length < 2 ^ 61 ∧ info.length < 2 ^ 61 ∧
      okmLen ≤ hkdfMaxOkmLen ∧
      saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧ ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧
      infoPtr.toNat + info.length ≤ 2 ^ 64 ∧ okmPtr.toNat + okmLen ≤ 2 ^ 64⌝ ∗
    shaInv ∗
    ptsTo saltPtr dqSalt salt ∗
    ptsTo ikmPtr dqIkm ikm ∗
    ptsTo infoPtr dqInfo info ∗
    ptsToUninit okmPtr okmLen
  post := fun _ _ =>
    shaInv ∗
    ptsTo saltPtr dqSalt salt ∗
    ptsTo ikmPtr dqIkm ikm ∗
    ptsTo infoPtr dqInfo info ∗
    ptsTo okmPtr .full (hkdfToSliceUnchecked F salt ikm info okmLen)

@[simp] theorem hkdfToSliceCallSpec_frameX16 (F : ShaCompress) (shaInv : SepProp) (sn : Nat)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqS dqI dqN : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) :
    (hkdfToSliceCallSpec F shaInv sn saltPtr ikmPtr infoPtr okmPtr dqS dqI dqN salt ikm info okmLen).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem hkdfToSliceCallSpec_frameX30 (F : ShaCompress) (shaInv : SepProp) (sn : Nat)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqS dqI dqN : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) :
    (hkdfToSliceCallSpec F shaInv sn saltPtr ikmPtr infoPtr okmPtr dqS dqI dqN salt ikm info okmLen).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `Authenticator::update(&mut self @ x0, ep @ x1, k @ x2/x3)` (`spqrAuthUpdateSym`). -/
@[expose] def authUpdateCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = ep ∧ rb.x2 = kPtr ∧ rb.x3 = BitVec.ofNat 64 k.length ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      kPtr.toNat + k.length ≤ 2 ^ 64 ∧
      auth.rootKey.length + k.length ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    AuthenticatorOwn block selfPtr .full auth ∗
    ptsTo kPtr dqK k ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      AuthenticatorOwn block selfPtr .full (auth.update F ep k) ∗
      ptsTo kPtr dqK k ∗
      heap physAfter slotsAfter

@[simp] theorem authUpdateCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (authUpdateCallSpec F heap block selfPtr kPtr dqK auth ep k pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem authUpdateCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (authUpdateCallSpec F heap block selfPtr kPtr dqK auth ep k pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `<PolyEncoder as Encoder>::encode_bytes(msg @ x0/x1, sret @ x8)` (`spqrPolyEncoderEncodeBytesSym`). -/
@[expose] def polyEncoderEncodeBytesCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (res : Except EncodingError PolyEncoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msg.length ∧
      PolyEncoder.encodeBytes msg = .ok res ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      msg.length < 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x190 ∗
    ptsTo msgPtr dqMsg msg ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      PolyEncoderEncodeResOwn block sretPtr res ∗
      ptsTo msgPtr dqMsg msg ∗
      heap physAfter slotsAfter

@[simp] theorem polyEncoderEncodeBytesCallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (msg : List (BitVec 8)) (res : Except EncodingError PolyEncoder) (pa sa pn sln sn : Nat) :
    (polyEncoderEncodeBytesCallSpec heap block sretPtr msgPtr dqMsg msg res pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem polyEncoderEncodeBytesCallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (msg : List (BitVec 8)) (res : Except EncodingError PolyEncoder) (pa sa pn sln sn : Nat) :
    (polyEncoderEncodeBytesCallSpec heap block sretPtr msgPtr dqMsg msg res pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `<PolyDecoder as Decoder>::add_chunk(&mut self @ x0, chunk @ x1)` (`spqrPolyDecoderAddChunkSym`). -/
@[expose] def polyDecoderAddChunkCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec dec' : PolyDecoder) (chunk : Chunk)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = chunkPtr ∧
      dec.addChunk chunk = .ok dec' ∧ PolyDecoderWf dec ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    PolyDecoderOwn block selfPtr .full dec ∗
    ChunkOwn chunkPtr dqChunk chunk ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter ∧
        PolyDecoderWf dec' ∧ dec'.ptsNeeded = dec.ptsNeeded⌝ ∗
      PolyDecoderOwn block selfPtr .full dec' ∗
      ChunkOwn chunkPtr dqChunk chunk ∗
      heap physAfter slotsAfter

@[simp] theorem polyDecoderAddChunkCallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (dec dec' : PolyDecoder) (chunk : Chunk) (pa sa pn sln sn : Nat) :
    (polyDecoderAddChunkCallSpec heap block selfPtr chunkPtr dqChunk dec dec' chunk pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem polyDecoderAddChunkCallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (dec dec' : PolyDecoder) (chunk : Chunk) (pa sa pn sln sn : Nat) :
    (polyDecoderAddChunkCallSpec heap block selfPtr chunkPtr dqChunk dec dec' chunk pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `<PolyDecoder as Decoder>::decoded_message(&self @ x0, sret @ x8)` (`spqrPolyDecoderDecodedMsgSym`). -/
@[expose] def polyDecoderDecodedMsgCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder)
    (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      dec.decodedMessage = .ok optMsg ∧ DecoderRecvWf dec ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    PolyDecoderOwn block selfPtr dqDec dec ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrOptByteVecOwn block sretPtr .full optMsg ∗
      PolyDecoderOwn block selfPtr dqDec dec ∗
      heap physAfter slotsAfter

@[simp] theorem polyDecoderDecodedMsgCallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8))) (pa sa pn sln sn : Nat) :
    (polyDecoderDecodedMsgCallSpec heap block selfPtr sretPtr dqDec dec optMsg pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem polyDecoderDecodedMsgCallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8))) (pa sa pn sln sn : Nat) :
    (polyDecoderDecodedMsgCallSpec heap block selfPtr sretPtr dqDec dec optMsg pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `libcrux_ml_kem::mlkem768::incremental::validate_pk_bytes(hdr @ x0/x1, ek @ x2/x3)`
(`extMlKemValidatePkSym`). Returns `0xff` on valid `(hdr, ek)` and `0` or `2` otherwise. -/
@[expose] def mlKemValidatePkCallSpec (K : MlKem) (stackNeed : Nat)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac)
    (hdr ek : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧
      rb.x2 = ekPtr ∧ rb.x3 = BitVec.ofNat 64 ek.length ∧
      hdr.length < 2 ^ 64 ∧ ek.length < 2 ^ 64 ∧
      hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧ ekPtr.toNat + ek.length ≤ 2 ^ 64⌝ ∗
    ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek
  post := fun _ rb' =>
    ⌜if K.validPkBytes hdr ek then rb'.x0 = 0xff#64 else (rb'.x0 = 0#64 ∨ rb'.x0 = 2#64)⌝ ∗
    ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek

@[simp] theorem mlKemValidatePkCallSpec_frameX16 (K : MlKem) (sn : Nat)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) :
    (mlKemValidatePkCallSpec K sn hdrPtr ekPtr dqHdr dqEk hdr ek).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem mlKemValidatePkCallSpec_frameX30 (K : MlKem) (sn : Nat)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) :
    (mlKemValidatePkCallSpec K sn hdrPtr ekPtr dqHdr dqEk hdr ek).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `libcrux_ml_kem::mlkem768::incremental::encapsulate2(es @ x0, ek @ x1, sret @ x8)`
(`extMlKemEncaps2Sym`). -/
@[expose] def mlKemEncaps2CallSpec (K : MlKem) (stackNeed : Nat)
    (esPtr ekPtr sretPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = esPtr ∧ rb.x1 = ekPtr ∧ rb.x8 = sretPtr ∧
      esPtr.toNat + 2080 ≤ 2 ^ 64 ∧ ekPtr.toNat + 1152 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗
    ptsTo esPtr dqEs esVec.toList ∗
    ptsTo ekPtr dqEk ekVec.toList ∗
    ptsToUninit sretPtr 128
  post := fun _ _ =>
    ptsTo esPtr dqEs esVec.toList ∗
    ptsTo ekPtr dqEk ekVec.toList ∗
    ptsTo sretPtr .full (K.encaps2 esVec ekVec).toList

@[simp] theorem mlKemEncaps2CallSpec_frameX16 (K : MlKem) (sn : Nat)
    (esPtr ekPtr sretPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152) :
    (mlKemEncaps2CallSpec K sn esPtr ekPtr sretPtr dqEs dqEk esVec ekVec).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem mlKemEncaps2CallSpec_frameX30 (K : MlKem) (sn : Nat)
    (esPtr ekPtr sretPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152) :
    (mlKemEncaps2CallSpec K sn esPtr ekPtr sretPtr dqEs dqEk esVec ekVec).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `libcrux_ml_kem::mlkem768::incremental::decapsulate_compressed_key(dk @ x0, ct1 @ x1, ct2 @ x2, sret @ x8)`
(`extMlKemDecapsSym`). -/
@[expose] def mlKemDecapsCallSpec (K : MlKem) (stackNeed : Nat)
    (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = ct1Ptr ∧ rb.x2 = ct2Ptr ∧ rb.x8 = sretPtr ∧
      dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
      ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo dkPtr dqDk dkVec.toList ∗
    ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
    ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo dkPtr dqDk dkVec.toList ∗
    ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
    ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
    ptsTo sretPtr .full (K.decaps dkVec ct1Vec ct2Vec).toList

@[simp] theorem mlKemDecapsCallSpec_frameX16 (K : MlKem) (sn : Nat)
    (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128) :
    (mlKemDecapsCallSpec K sn dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem mlKemDecapsCallSpec_frameX30 (K : MlKem) (sn : Nat)
    (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128) :
    (mlKemDecapsCallSpec K sn dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `libcrux_hmac::hmac(Sha256 @ w0=0, key @ x1/x2, data @ x3/x4, Some(32) @ w5=1/x6=32, sret @ x8)`
(`extLibcruxHmacSym`). -/
@[expose] def libcruxHmacSha256CallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac)
    (key data : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = 0#8 ∧
      rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 key.length ∧
      rb.x3 = dataPtr ∧ rb.x4 = BitVec.ofNat 64 data.length ∧
      rb.x5.truncate 8 = 1#8 ∧ rb.x6 = 32#64 ∧ rb.x8 = sretPtr ∧
      key.length < 2 ^ 32 ∧ data.length < 2 ^ 32 ∧
      keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ dataPtr.toNat + data.length ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ptsTo keyPtr dqKey key ∗
    ptsTo dataPtr dqData data ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block sretPtr .full ((hmacWith F key data).take 32) ∗
      ptsTo keyPtr dqKey key ∗
      ptsTo dataPtr dqData data ∗
      heap physAfter slotsAfter

@[simp] theorem libcruxHmacSha256CallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac)
    (key data : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (libcruxHmacSha256CallSpec F heap block sretPtr keyPtr dataPtr dqKey dqData key data pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem libcruxHmacSha256CallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac)
    (key data : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (libcruxHmacSha256CallSpec F heap block sretPtr keyPtr dataPtr dqKey dqData key data pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Parameterized runtime, external crypto, and sibling callee contracts for `ChunkedRecv*`
and `StatesRecv*`. -/
structure SpqrRecvDeps (F : ShaCompress) (K : MlKem)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  allocSN : Nat
  allocZeroedSN : Nat
  deallocSN : Nat
  reallocSN : Nat
  concat2SN : Nat
  concat3SN : Nat
  hkdfSN : Nat
  authUpdateSN : Nat
  authUpdatePhysNeed : Authenticator → Nat
  authUpdateSlotsNeed : Authenticator → Nat
  auth_update_phys_ge :
    ∀ a : Authenticator, mallocPhysCost (a.rootKey.length + 32) ≤ authUpdatePhysNeed a
  encodeBytesSN : Nat
  encodeBytesPhysNeed : Nat → Nat
  encodeBytesSlotsNeed : Nat → Nat
  addChunkSN : Nat
  addChunkPhysNeed : Nat
  addChunkSlotsNeed : Nat
  decodedMsgSN : Nat
  decodedMsgPhysNeed : Nat → Nat
  decodedMsgSlotsNeed : Nat → Nat
  validatePkSN : Nat
  encaps2SN : Nat
  decapsSN : Nat
  hmacSN : Nat
  hmacPhysNeed : Nat
  hmacSlotsNeed : Nat
  dropPoly16SN : Nat
  dropSortedSet16SN : Nat
  dropCt2SampledSN : Nat
  dropEkRecvCt1SampledSN : Nat
  dropHeaderSentSN : Nat
  dropCt1RecvSN : Nat
  dropEkSentCt1RecvSN : Nat
  shim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  alloc_ok : ∀ pa sa : Nat,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa allocSN)
  alloc_zeroed_ok : ∀ pa sa : Nat,
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa allocZeroedSN)
  dealloc_ok : ∀ (ptr : BitVec 64) (req pa sa : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocSN)
  realloc_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq pa sa reallocSN)
  memcpy_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq srcBs)
  is_non_zero_ok : AbiCallOk onExit (pl.atomAddr isNonZeroAtom.id) ctx isNonZeroCallSpec
  slice_concat2_ok :
    ∀ (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
      (s0 s1 : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2CallSpec m.Heap m.Block sret slicesPtr p0 p1
          dqArr dq0 dq1 s0 s1 pa sa concat2SN)
  slice_concat3_ok :
    ∀ (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
      (s0 s1 s2 : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat3CallSpec m.Heap m.Block sret slicesPtr p0 p1 p2
          dqArr dq0 dq1 dq2 s0 s1 s2 pa sa concat3SN)
  hkdf_to_slice_ok :
    ∀ (pa sa : Nat) (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqS dqI dqN : Dfrac)
      (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) hkdfSN saltPtr ikmPtr infoPtr okmPtr dqS dqI dqN salt ikm info okmLen)
  auth_update_ok :
    ∀ (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
      (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8)) (pa sa : Nat),
      k.length ≤ 32 →
      AbiCallOk onExit (pl.symAddr spqrAuthUpdateSym) ctx
        (authUpdateCallSpec F m.Heap m.Block selfPtr kPtr dqK auth ep k pa sa
          (authUpdatePhysNeed auth) (authUpdateSlotsNeed auth) authUpdateSN)
  poly_encode_bytes_ok :
    ∀ (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
      (res : Except EncodingError PolyEncoder) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
        (polyEncoderEncodeBytesCallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
          (encodeBytesPhysNeed msg.length) (encodeBytesSlotsNeed msg.length) encodeBytesSN)
  poly_add_chunk_ok :
    ∀ (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec dec' : PolyDecoder)
      (chunk : Chunk) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr spqrPolyDecoderAddChunkSym) ctx
        (polyDecoderAddChunkCallSpec m.Heap m.Block selfPtr chunkPtr dqChunk dec dec' chunk pa sa
          addChunkPhysNeed addChunkSlotsNeed addChunkSN)
  poly_decoded_msg_ok :
    ∀ (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder)
      (optMsg : Option (List (BitVec 8))) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx
        (polyDecoderDecodedMsgCallSpec m.Heap m.Block selfPtr sretPtr dqDec dec optMsg pa sa
          (decodedMsgPhysNeed dec.ptsNeeded) (decodedMsgSlotsNeed dec.ptsNeeded) decodedMsgSN)
  validate_pk_ok :
    ∀ (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMlKemValidatePkSym) ctx
        (mlKemValidatePkCallSpec K validatePkSN hdrPtr ekPtr dqHdr dqEk hdr ek)
  encaps2_ok :
    ∀ (esPtr ekPtr sretPtr : BitVec 64) (dqEs dqEk : Dfrac)
      (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152),
      AbiCallOk onExit (pl.symAddr extMlKemEncaps2Sym) ctx
        (mlKemEncaps2CallSpec K encaps2SN esPtr ekPtr sretPtr dqEs dqEk esVec ekVec)
  decaps_ok :
    ∀ (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
      (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960)
      (ct2Vec : List.Vector (BitVec 8) 128),
      AbiCallOk onExit (pl.symAddr extMlKemDecapsSym) ctx
        (mlKemDecapsCallSpec K decapsSN dkPtr ct1Ptr ct2Ptr sretPtr
          dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec)
  hmac_ok :
    ∀ (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac)
      (key data : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extLibcruxHmacSym) ctx
        (libcruxHmacSha256CallSpec F m.Heap m.Block sretPtr keyPtr dataPtr
          dqKey dqData key data pa sa hmacPhysNeed hmacSlotsNeed hmacSN)
  drop_poly16_pts_ok : ∀ (ptr : BitVec 64) (pts : List Point) (pa sa : Nat),
    pts.length = 16 →
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueSpec m.Heap ptr 0x180 (PointSliceOwn m.Block ptr .full pts) pa sa dropPoly16SN)
  drop_poly16_polys_ok : ∀ (ptr : BitVec 64) (polys : List Poly) (pa sa : Nat),
    polys.length = 16 →
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueSpec m.Heap ptr 0x180 (PolySliceOwn m.Block ptr .full polys) pa sa dropPoly16SN)
  drop_sorted_set16_ok : ∀ (ptr : BitVec 64) (sets : List SortedSetPt) (pa sa : Nat),
    sets.length = 16 →
    AbiCallOk onExit (pl.atomAddr dropGlueSortedSet16Atom.id) ctx
      (dropGlueSpec m.Heap ptr 0x180 (SortedSetSliceOwn m.Block ptr .full sets) pa sa
        dropSortedSet16SN)
  drop_chunked_ct2_sampled_ok :
    ∀ (ptr : BitVec 64)
      (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
      (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr dropGlueChunkedCt2SampledAtom.id) ctx
        (dropGlueSpec m.Heap ptr 0x1c8 (ChunkedCt2SampledOwn m.Block ptr .full s) pa sa
          dropCt2SampledSN)
  drop_chunked_ek_recv_ct1_sampled_ok :
    ∀ (ptr : BitVec 64)
      (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
        spqrPolyApi (spqrAuthApi F))
      (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr dropGlueChunkedEkRecvCt1SampledAtom.id) ctx
        (dropGlueSpec m.Heap ptr 0x210 (ChunkedEkReceivedCt1SampledOwn m.Block ptr .full s) pa sa
          dropEkRecvCt1SampledSN)
  drop_chunked_header_sent_ok :
    ∀ (ptr : BitVec 64)
      (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
      (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr dropGlueChunkedHeaderSentAtom.id) ctx
        (dropGlueSpec m.Heap ptr 0x370 (ChunkedHeaderSentOwn m.Block ptr .full s) pa sa
          dropHeaderSentSN)
  drop_chunked_ct1_recv_ok :
    ∀ (ptr : BitVec 64)
      (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
      (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr dropGlueChunkedCt1RecvAtom.id) ctx
        (dropGlueSpec m.Heap ptr 0x1f8 (ChunkedCt1ReceivedOwn m.Block ptr .full s) pa sa
          dropCt1RecvSN)
  drop_chunked_ek_sent_ct1_recv_ok :
    ∀ (ptr : BitVec 64)
      (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
        spqrPolyApi (spqrAuthApi F))
      (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr dropGlueChunkedEkSentCt1RecvAtom.id) ctx
        (dropGlueSpec m.Heap ptr 0x1f8 (ChunkedEkSentCt1ReceivedOwn m.Block ptr .full s) pa sa
          dropEkSentCt1RecvSN)


/-- `free(ptr)` contract weakening `physAvail + freePhysRefund req` back to `physAvail`. -/
@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

@[simp] theorem freeBlockNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem freeBlockNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem SpqrRecvDeps.dealloc_no_refund_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (ptr : BitVec 64) (req pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa deps.deallocSN) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deps.deallocSN)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) (deps.dealloc_ok ptr req pa sa)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem SpqrRecvDeps.do_reserve_fresh_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize pa sa deps.allocSN) := by
  have hc1 : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hc2 : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  exact spqr_do_reserve_fresh_atom_ok m selfPtr oldPtr elemAlign elemSize pa sa deps.allocSN
    hc1 hc2 hpl.ven_do_reserve hpl.ven_fg_shim hpl.ven_fg_alloc deps.shim_ok (deps.alloc_ok pa sa)

theorem SpqrRecvDeps.do_reserve_grow_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat)
    (bs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        pa sa deps.reallocSN) := by
  have hc1 : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hc2 : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  exact spqr_do_reserve_grow_atom_ok m selfPtr oldPtr elemAlign elemSize oldCap bs
    pa sa deps.reallocSN hc1 hc2 hpl.ven_do_reserve hpl.ven_fg_realloc
    (fun oldReq => deps.realloc_ok oldPtr bs oldReq pa sa)

end LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps
