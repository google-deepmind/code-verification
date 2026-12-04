/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
public import Mathlib.Logic.Equiv.List

/-!
# Natural-number ids for `pqAtomicOps.Op ⊕ pqAtomicSamplers.Samp` (`PqOpCode`)

Untrusted. An injective `pqOpEnc : AtomicPureOp ⊕ UniformSamplerTag AtomicBaseUnif → ℕ` with a
left inverse `pqOpDec`, used as the macro-id code of `opSampMacros` for every PQXDH interface over
`pqAtomicOps` / `pqAtomicSamplers`. Each constructor is mapped to a field list (constructor index
first) and the list is encoded by `Encodable (List ℕ)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqOpCode

open _root_.ReductionDsl (AtomicPureOp AtomicBaseUnif UniformSamplerTag pqAtomicOps pqAtomicSamplers)

/-- Field list of an `AtomicPureOp` (constructor index first). -/
@[expose] def pureOpCode : AtomicPureOp → List Nat
  | .pbytesLit w v => 0 :: w.natPred :: v.map UInt8.toNat
  | .pbytesCat m n => [1, m.natPred, n.natPred]
  | .pbytesCons b w => [2, b.toNat, w.natPred]
  | .pbytesWiden w d => [3, w.natPred, d.natPred]
  | .pbytesTakeK w k => [4, w.natPred, k.natPred]
  | .pbytesTake w => [5, w.natPred]
  | .pbytesDrop w => [6, w.natPred]
  | .pbytesLen w => [7, w.natPred]
  | .pbytesEq m n => [8, m.natPred, n.natPred]
  | .pbVarint => [9]
  | .bytesLit w v => 10 :: w.natPred :: v.map BitVec.toNat
  | .bytesCat m n => [11, m.natPred, n.natPred]
  | .bytesAppend8 => [12]
  | .bytesAppend16 => [13]
  | .bytesCons b w => [14, b.toNat, w.natPred]
  | .bytesWiden w d => [15, w.natPred, d.natPred]
  | .bytesTakeK w k => [16, w.natPred, k.natPred]
  | .bytesTake w => [17, w.natPred]
  | .bytesDrop w => [18, w.natPred]
  | .bytesLen w => [19, w.natPred]
  | .bytesEq m n => [20, m.natPred, n.natPred]
  | .bytesLtOp m n => [21, m.natPred, n.natPred]
  | .pbytesToBytes w => [22, w.natPred]
  | .bytesToPbytes w => [23, w.natPred]
  | .pu32Lit k => [24, k.toNat]
  | .pu32OfNat => [25]
  | .pu32ToNat => [26]
  | .pu32Eq => [27]
  | .pu32ToU32 => [28]
  | .u32ToPu32 => [29]
  | .u8Lit v => [30, v.toNat]
  | .u8OfNat => [31]
  | .u8ToNat => [32]
  | .u8Eq => [33]
  | .u8Lt => [34]
  | .u32Lit v => [35, v.toNat]
  | .u32OfNat => [36]
  | .u32ToNat => [37]
  | .u32Eq => [38]
  | .u32Lt => [39]
  | .u32Add => [40]
  | .u32Sub => [41]
  | .u32BeBytes => [42]
  | .u64Lit v => [43, v.toNat]
  | .u64OfNat => [44]
  | .u64ToNat => [45]
  | .u64Eq => [46]
  | .u64Lt => [47]
  | .u64Add => [48]
  | .u64Sub => [49]
  | .u64Trunc8 => [50]
  | .u64LeBytes => [51]
  | .bytesToU64Le => [52]
  | .finVal n => [53, n]
  | .finEq n => [54, n]
  | .bv128Lit v => [55, v.toNat]
  | .bv128Eq => [56]
  | .bv128Xor => [57]
  | .bv128ToBytes16 => [58]
  | .bytesToBv128 => [59]
  | .bv256Lit v => [60, v.toNat]
  | .bv256Eq => [61]
  | .bv256ToPbytes32 => [62]
  | .pbytesToBv256 => [63]
  | .bv256ToBytes32 => [64]
  | .bytesToBv256 => [65]
  | .bv512Lit v => [66, v.toNat]
  | .bv512ToBytes64 => [67]
  | .bv512ToPbytes64 => [68]
  | .idKeyOfPbytes => [69]
  | .idKeySerialize => [70]
  | .idKeyEq => [71]
  | .pkOfPbytes => [72]
  | .pkDeserialize => [73]
  | .pkSerialize => [74]
  | .pkEq => [75]
  | .plainDefault => [76]
  | .plainToBytes => [77]
  | .bytesToPlain => [78]
  | .fitPlain => [79]
  | .plainEq => [80]
  | .checkShortCiphertext => [81]
  | .parsePreKeyWire => [82]
  | .partneredInnerBytes => [83]
  | .wireInnerBytes => [84]
  | .splitWhisperWire => [85]
  | .isValidSignalWire => [86]
  | .signalMsgParse => [87]
  | .wrapWhisperWire => [88]
  | .wrapPreKeyWire => [89]
  | .spqrParsePreamble => [90]
  | .spqrAssembleMsg => [91]
  | .spqrStateSplit => [92]
  | .spqrStateJoin => [93]
  | .ghostStateSplit => [94]
  | .ghostStateJoin => [95]
  | .encodeSessionRecord => [96]

/-- Per-constructor field decoders, indexed by constructor index. -/
@[expose] def pureOpDecoders : List (List Nat → Option AtomicPureOp) := [
  (fun | w :: v => some (.pbytesLit w.succPNat (v.map UInt8.ofNat)) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [m, n] => some (.pbytesCat m.succPNat n.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [b, w] => some (.pbytesCons (UInt8.ofNat b) w.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [w, d] => some (.pbytesWiden w.succPNat d.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [w, k] => some (.pbytesTakeK w.succPNat k.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [w] => some (.pbytesTake w.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [w] => some (.pbytesDrop w.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [w] => some (.pbytesLen w.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [m, n] => some (.pbytesEq m.succPNat n.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.pbVarint) | _ => none : List Nat → Option AtomicPureOp),
  (fun | w :: v => some (.bytesLit w.succPNat (v.map (BitVec.ofNat 8))) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [m, n] => some (.bytesCat m.succPNat n.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bytesAppend8) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bytesAppend16) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [b, w] => some (.bytesCons (BitVec.ofNat 8 b) w.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [w, d] => some (.bytesWiden w.succPNat d.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [w, k] => some (.bytesTakeK w.succPNat k.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [w] => some (.bytesTake w.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [w] => some (.bytesDrop w.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [w] => some (.bytesLen w.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [m, n] => some (.bytesEq m.succPNat n.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [m, n] => some (.bytesLtOp m.succPNat n.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [w] => some (.pbytesToBytes w.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [w] => some (.bytesToPbytes w.succPNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [k] => some (.pu32Lit (UInt32.ofNat k)) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.pu32OfNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.pu32ToNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.pu32Eq) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.pu32ToU32) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u32ToPu32) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [v] => some (.u8Lit (BitVec.ofNat 8 v)) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u8OfNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u8ToNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u8Eq) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u8Lt) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [v] => some (.u32Lit (BitVec.ofNat 32 v)) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u32OfNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u32ToNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u32Eq) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u32Lt) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u32Add) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u32Sub) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u32BeBytes) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [v] => some (.u64Lit (BitVec.ofNat 64 v)) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u64OfNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u64ToNat) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u64Eq) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u64Lt) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u64Add) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u64Sub) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u64Trunc8) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.u64LeBytes) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bytesToU64Le) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [n] => some (.finVal n) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [n] => some (.finEq n) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [v] => some (.bv128Lit (BitVec.ofNat 128 v)) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bv128Eq) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bv128Xor) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bv128ToBytes16) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bytesToBv128) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [v] => some (.bv256Lit (BitVec.ofNat 256 v)) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bv256Eq) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bv256ToPbytes32) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.pbytesToBv256) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bv256ToBytes32) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bytesToBv256) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [v] => some (.bv512Lit (BitVec.ofNat 512 v)) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bv512ToBytes64) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bv512ToPbytes64) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.idKeyOfPbytes) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.idKeySerialize) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.idKeyEq) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.pkOfPbytes) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.pkDeserialize) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.pkSerialize) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.pkEq) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.plainDefault) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.plainToBytes) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.bytesToPlain) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.fitPlain) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.plainEq) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.checkShortCiphertext) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.parsePreKeyWire) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.partneredInnerBytes) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.wireInnerBytes) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.splitWhisperWire) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.isValidSignalWire) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.signalMsgParse) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.wrapWhisperWire) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.wrapPreKeyWire) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.spqrParsePreamble) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.spqrAssembleMsg) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.spqrStateSplit) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.spqrStateJoin) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.ghostStateSplit) | _ => none : List Nat → Option AtomicPureOp),
  (fun | [] => some (.ghostStateJoin) | _ => none : List Nat → Option AtomicPureOp),
  fun | [] => some (.encodeSessionRecord) | _ => none]

/-- Decoder for `pureOpCode`. -/
@[expose] def pureOpDecode : List Nat → Option AtomicPureOp
  | [] => none
  | i :: r => (pureOpDecoders[i]?).bind fun d => d r

theorem pureOpDecode_cons (i : Nat) (r : List Nat) (d : List Nat → Option AtomicPureOp)
    (h : pureOpDecoders[i]? = some d) : pureOpDecode (i :: r) = d r := by
  simp [pureOpDecode, h]

theorem pureOpDecode_code (o : AtomicPureOp) : pureOpDecode (pureOpCode o) = some o := by
  cases o <;> (rw [pureOpCode, pureOpDecode_cons _ _ _ rfl]; try simp [Function.comp_def])

/-- Field list of a uniform sampler tag. -/
@[expose] def sampCode : UniformSamplerTag AtomicBaseUnif → List Nat
  | .bool => [0]
  | .index N => [1, N]
  | .base .bv128 => [2]
  | .base .bv256 => [3]
  | .base .bv512 => [4]

/-- Decoder for `sampCode`. -/
@[expose] def sampDecode : List Nat → Option (UniformSamplerTag AtomicBaseUnif)
  | [0] => some .bool
  | [1, N] => some (.index N)
  | [2] => some (.base .bv128)
  | [3] => some (.base .bv256)
  | [4] => some (.base .bv512)
  | _ => none

theorem sampDecode_code (s : UniformSamplerTag AtomicBaseUnif) :
    sampDecode (sampCode s) = some s := by
  rcases s with _ | _ | b
  · rfl
  · rfl
  · cases b <;> rfl

/-- Macro id of an op or sampler. -/
@[expose] def pqOpEnc : AtomicPureOp ⊕ UniformSamplerTag AtomicBaseUnif → Nat
  | .inl o => Encodable.encode (0 :: pureOpCode o)
  | .inr s => Encodable.encode (1 :: sampCode s)

/-- Decoder for `pqOpEnc`. -/
@[expose] def pqOpDec (n : Nat) : Option (AtomicPureOp ⊕ UniformSamplerTag AtomicBaseUnif) :=
  match (Encodable.decode n : Option (List Nat)) with
  | some (0 :: l) => (pureOpDecode l).map Sum.inl
  | some (1 :: l) => (sampDecode l).map Sum.inr
  | _ => none

theorem pqOpDec_enc (i : AtomicPureOp ⊕ UniformSamplerTag AtomicBaseUnif) :
    pqOpDec (pqOpEnc i) = some i := by
  rcases i with o | s
  · simp [pqOpEnc, pqOpDec, pureOpDecode_code]
  · simp [pqOpEnc, pqOpDec, sampDecode_code]

/-- The same statement at the `Ops` / `Samplers` level used by `g5_e2eSum`. -/
theorem pqOpDec_enc' (i : pqAtomicOps.Op ⊕ pqAtomicSamplers.Samp) :
    pqOpDec (pqOpEnc i) = some i :=
  pqOpDec_enc i

/-- Base-sampler ids. -/
@[expose] def pqSampId (b : AtomicBaseUnif) : Nat := pqOpEnc (.inr (.base b))

theorem pqOpDec_sampId (b : AtomicBaseUnif) : pqOpDec (pqSampId b) = some (.inr (.base b)) :=
  pqOpDec_enc _

end Computational.Proofs.WordRAM.Compile.PqOpCode
