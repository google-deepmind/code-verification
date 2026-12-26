/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import

/-!
# `libsignal_cli_ratchet` SPQR Send Ownership Predicates & Helpers (`Cli.SpqrSendDefs`)

Core SPQR v1.6.0 memory ownership predicates (`rfl`-unified with `Protocol.DefsLayout.RustVecU8Own`
and `Spqr.Defs.*`), symmetric `Chain` / `VecDeque<ChainEpoch>` / `Message` / `SpqrError` layouts,
and shared `Reaches` framing helpers for [LibsignalBinary](../../../README.md).
Re-exports
`Cli.SpqrSendPlacement` symbols, atom abbreviations, and context definitions.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_mono_left sepConj_mono_right
  bupd_frame_l bupd_frame_r ptsTo_uninit_of_full
)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt SortedSetPt Poly Point PolyEncoder ProtoPolynomialEncoder
  PolyDecoder ProtoPolynomialDecoder PolynomialError EncodingError
  Chunk Authenticator ProtoAuthenticator
  ChainParamsPB EpochSecret Error
  ChainEpochDirection EpochDirectionPB ChainEpoch ChainEpochPB Chain ChainPB
  VersionNegotiationPB Message spqrPolyApi
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own OptVecU8Own RustVecU8SliceOwn
)

/-! ## 4. Core SPQR v1.6.0 Ownership Predicates (`rfl`-Unified with `Protocol` & `Spqr`) -/

/-- `RustVecU8Own` and `SpqrByteVecOwn` are definitionally identical (`24` B `Vec<u8>`). -/
abbrev SpqrByteVecOwn := RustVecU8Own

/-- `OptVecU8Own` and `SpqrOptByteVecOwn` are definitionally identical (`24` B `Option<Vec<u8>>`). -/
abbrev SpqrOptByteVecOwn := OptVecU8Own

/-- `RustVecU8SliceOwn` and `SpqrByteVecSliceOwn` are definitionally identical. -/
abbrev SpqrByteVecSliceOwn := RustVecU8SliceOwn

/-- Generic flat-element Rust `Vec<T>` (`24` B header at `hdrPtr`). -/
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

/-- `spqr::authenticator::Authenticator` (`48` B = `0x30` at `ptr`). -/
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

/-- Little-endian byte serialization of `List GF16` (`2` B per element). -/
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

/-- Little-endian byte serialization of `List Pt` (`4` B per element). -/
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

/-- `spqr::encoding::polynomial::PolyEncoder` (`0x190 = 400` B at `ptr`, align `8`). -/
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

/-- `pqrpb::PolynomialEncoder` (`0x38 = 56` B at `ptr`, align `8`). -/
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

/-- `spqr::encoding::polynomial::PolyDecoder` (`0x190 = 400` B at `ptr`, align `8`). -/
@[expose] def PolyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (dec : PolyDecoder) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ dec.pts.length = 16 ∧ dec.ptsNeeded < 2 ^ 64 ∧
      pad.length = 7⌝ ∗
    SortedSetSliceOwn block ptr dq dec.pts ∗
    ptsToU64 (ptr + 0x180#64) dq (BitVec.ofNat 64 dec.ptsNeeded) ∗
    ptsToU8 (ptr + 0x188#64) dq (if dec.isComplete then 1#8 else 0#8) ∗
    ptsTo (ptr + 0x189#64) dq pad

/-- `pqrpb::PolynomialDecoder` (`0x28 = 40` B at `ptr`, align `8`). -/
@[expose] def ProtoPolyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (pb : ProtoPolynomialDecoder) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
    SpqrNestedByteVecOwn block ptr dq pb.pts ∗
    ptsToU32 (ptr + 0x18#64) dq pb.ptsNeeded ∗
    ptsToU32 (ptr + 0x1c#64) dq pb.polys ∗
    ptsToU8 (ptr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
    ptsTo (ptr + 0x21#64) dq pad

/-- `PolynomialError` 1-byte discriminant. -/
@[expose] def polyErrorByte : PolynomialError → BitVec 8
  | .messageLengthEven => 0#8
  | .messageLengthTooLong => 1#8
  | .serializationInvalid => 2#8

/-- Niche `Err(err)` layout of `Result<PolyEncoder, EncodingError>` (`0x190 = 400` B at `ptr`). -/
@[expose] def PolyEncoderErrOwn (ptr : BitVec 64) (err : PolynomialError) : SepProp :=
  ⌜ptr.toNat + 0x190 ≤ 2 ^ 64⌝ ∗
  ptsToU64 ptr .full 2#64 ∗
  ptsToU8 (ptr + 8#64) .full (polyErrorByte err) ∗
  ptsToUninit (ptr + 9#64) (0x190 - 9)

/-- Result envelope of `PolyEncoder::encode_bytes` (`0x190 = 400` B at `ptr`). -/
@[expose] def PolyEncoderEncodeResOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (res : Except EncodingError PolyEncoder) : SepProp :=
  match res with
  | .ok enc => PolyEncoderOwn block ptr .full enc
  | .error (.polynomialError err) => PolyEncoderErrOwn ptr err
  | .error _ => ⌜False⌝

/-- `spqr::encoding::Chunk` (`0x22 = 34` B at `ptr`, align `2`). -/
@[expose] def ChunkOwn (ptr : BitVec 64) (dq : Dfrac) (c : Chunk) : SepProp :=
  ⌜ptr.toNat + 0x22 ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq c.data.toList ∗
  ptsToU16 (ptr + 0x20#64) dq c.index

/-! ## 5. Symmetric `Chain`, `VecDeque<ChainEpoch>`, `Message`, & `SpqrError` Layouts -/

/-- `spqr::chain::ChainEpochDirection` (`0x38 = 56` B at `ptr`, align `8`). -/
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

/-- `Option<pqrpb::chain::epoch::EpochDirection>` (`0x38 = 56` B; `-1` niche at `+0x00`). -/
@[expose] def OptEpochDirectionPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option EpochDirectionPB) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some pb => EpochDirectionPBOwn block ptr dq pb

/-- `spqr::chain::ChainEpoch` (`0x70 = 112` B at `ptr`, align `8`). -/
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

/-- `VecDeque<ChainEpoch>` (`0x20 = 32` B header at `hdrPtr`, stride `0x70 = 112` B). -/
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

/-- `Option<pqrpb::ChainParams>` (`12` B = `0x0c` at `ptr`, align `4`). -/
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

/-- `spqr::chain::Chain` (`0x58 = 88` B at `ptr`, align `8`). -/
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

/-- `pqrpb::Chain` (`0x50 = 80` B at `ptr`, align `8`). -/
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

/-- `Option<pqrpb::Chain>` (`0x50 = 80` B; `-1` niche at `+0x00`). -/
@[expose] def OptChainPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option ChainPB) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x50 ≤ 2 ^ 64 ∧ tail.length = 72⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some pb => ChainPBOwn block ptr dq pb

/-- `pqrpb::pq_ratchet_state::VersionNegotiation` (`0x30 = 48` B at `ptr`, align `8`). -/
@[expose] def VersionNegotiationPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (vn : VersionNegotiationPB) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    SpqrByteVecOwn block ptr dq vn.authKey ∗
    OptChainParamsPBOwn (ptr + 0x18#64) dq vn.chainParams ∗
    ptsToU32 (ptr + 0x24#64) dq vn.direction ∗
    ptsToU32 (ptr + 0x28#64) dq vn.minVersion ∗
    ptsTo (ptr + 0x2c#64) dq pad

/-- `Option<VersionNegotiation>` (`0x30 = 48` B; `-1` niche at `+0x00`). -/
@[expose] def OptVersionNegotiationPBOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option VersionNegotiationPB) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some vn => VersionNegotiationPBOwn block ptr dq vn

/-- `spqr::EpochSecret` (`0x20 = 32` B at `ptr`, align `8`). -/
@[expose] def EpochSecretOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (es : EpochSecret) : SepProp :=
  ⌜ptr.toNat + 0x20 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq es.secret ∗
  ptsToU64 (ptr + 0x18#64) dq es.epoch

/-- `spqr::v1::chunked::states::Message` (`0x30 = 48` B at `ptr`, align `8`). -/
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

/-- Variant discriminant byte (`0..15`) of `spqr::Error` at `+0x00`. -/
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

/-- Pure payload compatibility predicate on a `24`-byte `spqr::Error` buffer `bs`. -/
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

/-- `spqr::Error` (`0x18 = 24` B at `ptr`, align `8`). -/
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

/-- Niche-encoded `Result<Chain, spqr::Error>` (`0x58 = 88` B at `sretPtr`, align `8`). -/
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

/-- `Result<(u32, Vec<u8>), spqr::Error>` (`0x28 = 40` B at `sretPtr`, align `8`). -/
@[expose] def SendKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except Error (BitVec 32 × List (BitVec 8))) : SepProp :=
  match res with
  | .ok (idx, bs) =>
    ∃ₛ pad : List (BitVec 8),
      ⌜sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
      ptsToU64 sretPtr dq 0#64 ∗
      ptsToU32 (sretPtr + 8#64) dq idx ∗
      ptsTo (sretPtr + 0x0c#64) dq pad ∗
      SpqrByteVecOwn block (sretPtr + 0x10#64) dq bs
  | .error err =>
    ∃ₛ tail : List (BitVec 8),
      ⌜sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ tail.length = 8⌝ ∗
      ptsToU64 sretPtr dq 1#64 ∗
      SpqrErrorOwn (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x20#64) dq tail

/-! ## 6. Shared `Reaches` Framing Helpers -/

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
      (Entails.trans (sepConj_mono_left rest (ptsTo_uninit_of_full addr bs))
        (bupd_frame_r _ rest)))))
    (Entails.trans (sepConj_mono_right A (sepConj_mono_right B (bupd_frame_l C _)))
      (Entails.trans (sepConj_mono_right A (bupd_frame_l B _)) (bupd_frame_l A _)))

end LibsignalBinary.Proofs.Cli.SpqrSendDefs
