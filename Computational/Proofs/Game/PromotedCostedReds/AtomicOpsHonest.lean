/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
import Computational.Proofs.ReductionDsl.AtomicTablesHonest

/-!
# Honesty and Baseline Extension Verification for `AtomicOps`

Proves `SampSizeHonest` and unit-domain properties for `atomicBaseSamplers` and `atomicSamplers`,
`OpsSizeHonest` for all `atomic*Ops` sub-tables and composed bundles, and definitional preservation
of carriers, block sizes, and step costs over `Baseline1103`.
-/

public section

set_option autoImplicit false

open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoVerification.E2E (BinState Bytes)
open ReductionDsl (AtomicBaseUnif AtomicCurveCheckOp AtomicPureOp AtomicSort AtomicUnifBase B
  BinStT GhostStT OpsSizeHonest PB SampSizeHonest atomicAdapterOps atomicBaseSamplers
  atomicCurveCheckOps atomicE2EOps atomicFig8Ops atomicFsOps atomicGroupOps atomicPqxdhOps
  atomicPtDecOps atomicPtEncOps atomicPureOps atomicSamplers atomicSessionOps atomicSig
  atomicSpqrKemOps atomicSymOps binStBlocks bits ghostStBlocks joinSpqrPrev splitSpqrPrev)

namespace Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest

open OracleSpec OracleComp

/-! ## Re-exported size-honesty lemmas (canonical proofs in `AtomicTablesHonest`) -/

theorem blocks_pbytes_le_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (x : SignalPqxdh.Bytes) (M : ℕ) :
    ReductionDsl.AtomicSort.blocks ℓ Pt (.pbytes w) x ≤ M ↔ x.length ≤ M * w :=
  ReductionDsl.blocks_pbytes_le_iff ℓ Pt w x M

theorem fits_pbytes_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (M : ℕ) (x : SignalPqxdh.Bytes) :
    (PB (ℓ := ℓ) (Pt := Pt) w).Fits M x ↔ x.length ≤ M * w :=
  ReductionDsl.fits_pbytes_iff ℓ Pt w M x

theorem blocks_bytes_le_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (x : Bytes) (M : ℕ) :
    ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes w) x ≤ M ↔ x.length ≤ M * w :=
  ReductionDsl.blocks_bytes_le_iff ℓ Pt w x M

theorem fits_bytes_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (M : ℕ) (x : Bytes) :
    (B (ℓ := ℓ) (Pt := Pt) w).Fits M x ↔ x.length ≤ M * w :=
  ReductionDsl.fits_bytes_iff ℓ Pt w M x

theorem pbVarint_length_le_bits (n : ℕ) : (SignalPqxdh.pbVarint n).length ≤ bits n + 1 :=
  ReductionDsl.pbVarint_length_le_bits n

theorem splitSpqrPrev_fst_length_le :
    ∀ (fuel : ℕ) (bs : Bytes), (splitSpqrPrev fuel bs).1.length ≤ fuel :=
  ReductionDsl.splitSpqrPrev_fst_length_le

theorem splitSpqrPrev_snd_length_le :
    ∀ (fuel : ℕ) (bs : Bytes), (splitSpqrPrev fuel bs).2.length ≤ 35 :=
  ReductionDsl.splitSpqrPrev_snd_length_le

theorem splitSpqrPrev_fst_length_le_div36 :
    ∀ (fuel : ℕ) (bs : Bytes), (splitSpqrPrev fuel bs).1.length ≤ bs.length / 36 :=
  ReductionDsl.splitSpqrPrev_fst_length_le_div36

theorem joinSpqrPrev_length_le (entries : List (BitVec 32 × BitVec 256)) (tail : Bytes) :
    (joinSpqrPrev entries tail).length ≤ 36 * entries.length + 35 :=
  ReductionDsl.joinSpqrPrev_length_le entries tail

@[simp] theorem atomicBaseSamplers_sDom_eq_unit (ℓ : ℕ) (Pt : Type)
    (s : (atomicBaseSamplers ℓ Pt).Samp) :
    (atomicBaseSamplers ℓ Pt).sDom s = .unit := rfl

theorem atomicBaseSamplers_sizeHonest (ℓ : ℕ) (Pt : Type) :
    SampSizeHonest (atomicBaseSamplers ℓ Pt) :=
  ReductionDsl.atomicBaseSamplers_sizeHonest ℓ Pt

@[simp] theorem atomicSamplers_sDom_eq_unit (ℓ : ℕ) (Pt : Type) [SampleableType Pt]
    (s : (atomicSamplers ℓ Pt).Samp) :
    (atomicSamplers ℓ Pt).sDom s = .unit := rfl

theorem atomicSamplers_sizeHonest (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    SampSizeHonest (atomicSamplers ℓ Pt) :=
  ReductionDsl.atomicSamplers_sizeHonest ℓ Pt

theorem atomicPureOps_sizeHonest (ℓ : ℕ) (Pt : Type) : OpsSizeHonest (atomicPureOps ℓ Pt) :=
  ReductionDsl.atomicPureOps_sizeHonest ℓ Pt

theorem atomicCurveCheckOps_sizeHonest (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicCurveCheckOps ℓ decT encT) :=
  ReductionDsl.atomicCurveCheckOps_sizeHonest ℓ decT encT

theorem atomicPtEncOps_sizeHonest (ℓ : ℕ) {Pt : Type} (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicPtEncOps ℓ encT) :=
  ReductionDsl.atomicPtEncOps_sizeHonest ℓ encT

theorem atomicPtDecOps_sizeHonest (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) :
    OpsSizeHonest (atomicPtDecOps ℓ decT) :=
  ReductionDsl.atomicPtDecOps_sizeHonest ℓ decT

theorem atomicSymOps_sizeHonest (ℓ : ℕ) (Pt : Type) (C : Crypto) :
    OpsSizeHonest (atomicSymOps ℓ Pt C) :=
  ReductionDsl.atomicSymOps_sizeHonest ℓ Pt C

theorem atomicGroupOps_sizeHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (lam : Pt := 0) :
    OpsSizeHonest (atomicGroupOps ℓ Pt C Dh encPt lam) :=
  ReductionDsl.atomicGroupOps_sizeHonest ℓ Pt C Dh encPt lam

theorem atomicSpqrKemOps_sizeHonest (ℓ : ℕ) (Pt : Type) (C : Crypto)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem) :
    OpsSizeHonest (atomicSpqrKemOps ℓ Pt C K) :=
  ReductionDsl.atomicSpqrKemOps_sizeHonest ℓ Pt C K

theorem atomicPqxdhOps_sizeHonest (ℓ : ℕ) (Pt : Type) (P : SignalPqxdh.Primitives) :
    OpsSizeHonest (atomicPqxdhOps ℓ Pt P) :=
  ReductionDsl.atomicPqxdhOps_sizeHonest ℓ Pt P

theorem atomicAdapterOps_sizeHonest (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicAdapterOps ℓ decT encT) :=
  ReductionDsl.atomicAdapterOps_sizeHonest ℓ decT encT

theorem atomicFsOps_sizeHonest (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicFsOps ℓ Pt C encT) :=
  ReductionDsl.atomicFsOps_sizeHonest ℓ Pt C encT

theorem atomicFig8Ops_sizeHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt := 0) :
    OpsSizeHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) :=
  ReductionDsl.atomicFig8Ops_sizeHonest ℓ Pt C Dh encPt encT lam

/-- Size honesty of the session-layer operation bundle `atomicSessionOps`. -/
theorem atomicSessionOps_sizeHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt := 0) :
    OpsSizeHonest (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  ReductionDsl.atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam

/-- Size honesty of the end-to-end operation bundle `atomicE2EOps`. -/
theorem atomicE2EOps_sizeHonest (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicE2EOps ℓ P C K decT encT) :=
  ReductionDsl.atomicE2EOps_sizeHonest ℓ P C K decT encT

/-! ## Baseline extension preservation -/

namespace Baseline1103

inductive B1103Sort where
  | pbytes (w : ℕ+) | pu32 | bytes (w : ℕ+) | u8 | u32 | u64 | bv128 | bv256 | bv512
  | fin (n : ℕ) | pk | idKey | plain | ghostSt | binSt
  deriving DecidableEq

@[expose] def ιSort : B1103Sort → AtomicSort
  | .pbytes w => .pbytes w | .pu32 => .pu32 | .bytes w => .bytes w | .u8 => .u8 | .u32 => .u32
  | .u64 => .u64 | .bv128 => .bv128 | .bv256 => .bv256 | .bv512 => .bv512 | .fin n => .fin n
  | .pk => .pk | .idKey => .idKey | .plain => .plain | .ghostSt => .ghostSt | .binSt => .binSt

@[expose, reducible] def B1103Sort.den (ℓ : ℕ) : B1103Sort → Type
  | .pbytes _ => SignalPqxdh.Bytes | .pu32 => UInt32 | .bytes _ => Bytes | .u8 => BitVec 8
  | .u32 => BitVec 32 | .u64 => BitVec 64 | .bv128 => BitVec 128 | .bv256 => BitVec 256
  | .bv512 => BitVec 512 | .fin n => Fin n | .pk => PublicKey | .idKey => IdentityKey
  | .plain => Plain ℓ | .ghostSt => GhostState Bytes | .binSt => BinState

@[expose] def B1103Sort.blocks (ℓ : ℕ) : (s : B1103Sort) → s.den ℓ → ℕ
  | .pbytes w, x => (x.length + w - 1) / w
  | .pu32, _ => 1
  | .bytes w, x => (x.length + w - 1) / w
  | .u8, _ | .u32, _ | .u64, _ | .bv128, _ | .bv256, _ => 1
  | .plain, _ => ℓ / 32 + 1
  | .bv512, _ | .pk, _ | .idKey, _ => 2
  | .fin _, k => max 1 (bits k.val)
  | .ghostSt, g => ghostStBlocks g
  | .binSt, bs => binStBlocks bs

theorem ιSort_den_eq (ℓ : ℕ) (Pt : Type) (s : B1103Sort) :
    (atomicSig ℓ Pt).den (ιSort s) = s.den ℓ := by
  cases s <;> rfl

theorem ιSort_blocks_eq (ℓ : ℕ) (Pt : Type) (s : B1103Sort) :
    ∀ x : (atomicSig ℓ Pt).den (ιSort s),
      (atomicSig ℓ Pt).sz (ιSort s) x = s.blocks ℓ (cast (ιSort_den_eq ℓ Pt s) x) := by
  cases s <;> intro x <;> rfl

inductive B1103Unif where | bv256 | bv512 deriving DecidableEq

@[expose] def ιBaseUnif : B1103Unif → AtomicBaseUnif | .bv256 => .bv256 | .bv512 => .bv512

def ιUnif : B1103Unif → AtomicUnifBase | .bv256 => .bv256 | .bv512 => .bv512

@[expose] def B1103Unif.cost : B1103Unif → ℕ | .bv256 => 1 | .bv512 => 2

theorem ιUnif_cost_eq (b : B1103Unif) (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    (atomicBaseSamplers ℓ Pt).sCost (.base (ιBaseUnif b)) = b.cost ∧
      (atomicSamplers ℓ Pt).sCost (.base (ιUnif b)) = b.cost := by
  cases b <;> exact ⟨rfl, rfl⟩

inductive B1103PureOp where
  | pbytesLit (w : ℕ+) (v : SignalPqxdh.Bytes) | pbytesCat (m n : ℕ+)
  | pbytesCons (b : UInt8) (w : ℕ+) | pbytesWiden (w d : ℕ+) | pbytesTakeK (w k : ℕ+)
  | pbytesTake (w : ℕ+) | pbytesDrop (w : ℕ+) | pbytesLen (w : ℕ+) | pbytesEq (m n : ℕ+)
  | bytesLit (w : ℕ+) (v : Bytes) | bytesCat (m n : ℕ+) | bytesCons (b : BitVec 8) (w : ℕ+)
  | bytesWiden (w d : ℕ+) | bytesTakeK (w k : ℕ+) | bytesTake (w : ℕ+) | bytesDrop (w : ℕ+)
  | bytesLen (w : ℕ+) | bytesEq (m n : ℕ+) | bytesLtOp (m n : ℕ+)
  | pbytesToBytes (w : ℕ+) | bytesToPbytes (w : ℕ+)
  | pu32Lit (k : UInt32) | pu32OfNat | pu32ToNat | pu32Eq | pu32ToU32 | u32ToPu32
  | u8Lit (v : BitVec 8) | u8OfNat | u8ToNat | u8Eq | u8Lt
  | u32Lit (v : BitVec 32) | u32OfNat | u32ToNat | u32Eq | u32Lt | u32Add | u32Sub | u32BeBytes
  | u64Lit (v : BitVec 64) | u64OfNat | u64ToNat | u64Eq | u64Lt | u64Add | u64Sub | u64Trunc8
  | finVal (n : ℕ) | finEq (n : ℕ) | bv128Eq
  | bv256Lit (v : BitVec 256) | bv256Eq | bv256ToPbytes32 | pbytesToBv256
  | bv256ToBytes32 | bytesToBv256 | bv512Lit (v : BitVec 512) | bv512ToBytes64
  | idKeyOfPbytes | idKeySerialize | idKeyEq
  | pkOfPbytes | pkDeserialize | pkSerialize | pkEq
  | plainDefault | plainToBytes | bytesToPlain | plainEq
  | checkShortCiphertext | parsePreKeyWire | partneredInnerBytes | wireInnerBytes
  | splitWhisperWire | isValidSignalWire | signalMsgParse | wrapWhisperWire | wrapPreKeyWire
  | spqrParsePreamble | spqrAssembleMsg | spqrStateSplit | spqrStateJoin
  | ghostStateSplit | ghostStateJoin | encodeSessionRecord

def ιPureOp : B1103PureOp → AtomicPureOp
  | .pbytesLit w v => .pbytesLit w v | .pbytesCat m n => .pbytesCat m n
  | .pbytesCons b w => .pbytesCons b w | .pbytesWiden w d => .pbytesWiden w d
  | .pbytesTakeK w k => .pbytesTakeK w k | .pbytesTake w => .pbytesTake w
  | .pbytesDrop w => .pbytesDrop w | .pbytesLen w => .pbytesLen w | .pbytesEq m n => .pbytesEq m n
  | .bytesLit w v => .bytesLit w v | .bytesCat m n => .bytesCat m n
  | .bytesCons b w => .bytesCons b w | .bytesWiden w d => .bytesWiden w d
  | .bytesTakeK w k => .bytesTakeK w k | .bytesTake w => .bytesTake w
  | .bytesDrop w => .bytesDrop w | .bytesLen w => .bytesLen w | .bytesEq m n => .bytesEq m n
  | .bytesLtOp m n => .bytesLtOp m n | .pbytesToBytes w => .pbytesToBytes w
  | .bytesToPbytes w => .bytesToPbytes w | .pu32Lit k => .pu32Lit k | .pu32OfNat => .pu32OfNat
  | .pu32ToNat => .pu32ToNat | .pu32Eq => .pu32Eq | .pu32ToU32 => .pu32ToU32
  | .u32ToPu32 => .u32ToPu32 | .u8Lit v => .u8Lit v | .u8OfNat => .u8OfNat | .u8ToNat => .u8ToNat
  | .u8Eq => .u8Eq | .u8Lt => .u8Lt | .u32Lit v => .u32Lit v | .u32OfNat => .u32OfNat
  | .u32ToNat => .u32ToNat | .u32Eq => .u32Eq | .u32Lt => .u32Lt | .u32Add => .u32Add
  | .u32Sub => .u32Sub | .u32BeBytes => .u32BeBytes | .u64Lit v => .u64Lit v
  | .u64OfNat => .u64OfNat | .u64ToNat => .u64ToNat | .u64Eq => .u64Eq | .u64Lt => .u64Lt
  | .u64Add => .u64Add | .u64Sub => .u64Sub | .u64Trunc8 => .u64Trunc8 | .finVal n => .finVal n
  | .finEq n => .finEq n | .bv128Eq => .bv128Eq | .bv256Lit v => .bv256Lit v
  | .bv256Eq => .bv256Eq | .bv256ToPbytes32 => .bv256ToPbytes32
  | .pbytesToBv256 => .pbytesToBv256 | .bv256ToBytes32 => .bv256ToBytes32
  | .bytesToBv256 => .bytesToBv256 | .bv512Lit v => .bv512Lit v
  | .bv512ToBytes64 => .bv512ToBytes64 | .idKeyOfPbytes => .idKeyOfPbytes
  | .idKeySerialize => .idKeySerialize | .idKeyEq => .idKeyEq | .pkOfPbytes => .pkOfPbytes
  | .pkDeserialize => .pkDeserialize | .pkSerialize => .pkSerialize | .pkEq => .pkEq
  | .plainDefault => .plainDefault | .plainToBytes => .plainToBytes
  | .bytesToPlain => .bytesToPlain | .plainEq => .plainEq
  | .checkShortCiphertext => .checkShortCiphertext | .parsePreKeyWire => .parsePreKeyWire
  | .partneredInnerBytes => .partneredInnerBytes | .wireInnerBytes => .wireInnerBytes
  | .splitWhisperWire => .splitWhisperWire | .isValidSignalWire => .isValidSignalWire
  | .signalMsgParse => .signalMsgParse | .wrapWhisperWire => .wrapWhisperWire
  | .wrapPreKeyWire => .wrapPreKeyWire | .spqrParsePreamble => .spqrParsePreamble
  | .spqrAssembleMsg => .spqrAssembleMsg | .spqrStateSplit => .spqrStateSplit
  | .spqrStateJoin => .spqrStateJoin | .ghostStateSplit => .ghostStateSplit
  | .ghostStateJoin => .ghostStateJoin | .encodeSessionRecord => .encodeSessionRecord

@[expose] def B1103PureOp.cost (ℓ : ℕ) : B1103PureOp → ℕ
  | .pbytesLit w v => w + v.length | .pbytesCat m n | .pbytesEq m n => m + n
  | .pbytesCons _ w | .pbytesTake w | .pbytesDrop w => w + 1 | .pbytesWiden w d => w + d
  | .pbytesTakeK w k => w + k | .pbytesLen w => ((w : ℕ) + 31) / 32 + bits w + 1
  | .bytesLit w v => w + v.length | .bytesCat m n | .bytesEq m n | .bytesLtOp m n => m + n
  | .bytesCons _ w | .bytesTake w | .bytesDrop w => w + 1 | .bytesWiden w d => w + d
  | .bytesTakeK w k => w + k | .bytesLen w => ((w : ℕ) + 31) / 32 + bits w + 1
  | .pbytesToBytes w | .bytesToPbytes w => w
  | .pu32Lit _ | .pu32OfNat | .pu32Eq | .pu32ToU32 | .u32ToPu32 => 1
  | .pu32ToNat | .u32ToNat => 32
  | .u8Lit _ | .u8OfNat | .u8Eq | .u8Lt | .u64Trunc8 => 1
  | .u8ToNat => 8
  | .u32Lit _ | .u32OfNat | .u32Eq | .u32Lt | .u32Add | .u32Sub => 1
  | .u32BeBytes => 4
  | .u64Lit _ | .u64OfNat | .u64Eq | .u64Lt | .u64Add | .u64Sub => 2
  | .u64ToNat | .bv512ToBytes64 => 64
  | .finVal _ => 1
  | .finEq _ | .bv128Eq | .bv256Lit _ | .bv256Eq | .idKeyEq | .pkEq => 2
  | .bv256ToPbytes32 | .pbytesToBv256 | .bv256ToBytes32 | .bytesToBv256 => 32
  | .bv512Lit _ => 3
  | .idKeyOfPbytes | .idKeySerialize | .pkOfPbytes | .pkDeserialize | .pkSerialize => 33
  | .plainDefault | .plainToBytes | .bytesToPlain | .plainEq => ℓ / 32 + 2
  | .checkShortCiphertext => 4
  | .parsePreKeyWire | .wireInnerBytes => 96
  | .partneredInnerBytes => 128
  | .splitWhisperWire => 2
  | .isValidSignalWire | .signalMsgParse => ℓ / 32 + 18
  | .wrapWhisperWire => 2 * (ℓ / 32) + 28
  | .wrapPreKeyWire => 2 * (ℓ / 32) + 88
  | .spqrParsePreamble => 4
  | .spqrAssembleMsg => 6
  | .spqrStateSplit | .spqrStateJoin => 11200
  | .ghostStateSplit | .ghostStateJoin => 16
  | .encodeSessionRecord => 24576

theorem ιPureOp_injective : Function.Injective ιPureOp := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

theorem ιPureOp_cost_eq (ℓ : ℕ) (Pt : Type) (o : B1103PureOp) :
    (atomicPureOps ℓ Pt).cost (ιPureOp o) = o.cost ℓ := by
  cases o <;> rfl

inductive B1103CryptoOp where
  | x25519 | x25519Base | pow8 | isCanonical | sigSign | sigVerify
  | kemKeyGen | kemEncaps | kemDecaps | hkdfDerive96
  | sessionKeyPairGen | sessionRootCreateChain | chainStep | deriveMsgKeys
  | aes256CbcEnc | aes256CbcDec | signalMsgEncode | signalMsgVerifyMac
  | spqrV1InitOp | spqrNegotiateInit | spqrBraidSend | spqrBraidRecv
  | spqrChainFromVn | spqrChainAddEpoch | spqrChainNextKey
  deriving DecidableEq, Repr

@[expose] def B1103CryptoOp.cost (ℓ : ℕ) : B1103CryptoOp → ℕ
  | .x25519 | .x25519Base | .pow8 | .sessionKeyPairGen | .chainStep => 8
  | .isCanonical => 2
  | .sigSign | .sigVerify => 60
  | .kemKeyGen | .kemEncaps | .kemDecaps => 160
  | .hkdfDerive96 | .sessionRootCreateChain | .spqrChainFromVn => 16
  | .deriveMsgKeys | .spqrChainNextKey => 12
  | .aes256CbcEnc => 2 * (ℓ / 16 + 2) + 4
  | .aes256CbcDec => 2 * (ℓ / 16 + 2) + (ℓ / 32 + 6)
  | .signalMsgEncode => 4 * (ℓ / 32 + 12) + 204
  | .signalMsgVerifyMac => 2 * (ℓ / 32 + 12) + 8
  | .spqrV1InitOp => 210
  | .spqrNegotiateInit => 1600
  | .spqrBraidSend | .spqrBraidRecv => 3072
  | .spqrChainAddEpoch => 24

def ιE2EOp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    B1103PureOp ⊕ (AtomicCurveCheckOp ⊕ B1103CryptoOp) →
      (atomicE2EOps ℓ P C K decT encT).Op
  | .inl o => .inl (.inl (ιPureOp o))
  | .inr (.inl cc) => .inl (.inr cc)
  | .inr (.inr c) =>
    match c with
    | .x25519 => .inr (.inr (.inr (.inr .x25519)))
    | .x25519Base => .inr (.inr (.inr (.inr .x25519Base)))
    | .pow8 => .inr (.inr (.inr (.inr .pow8)))
    | .isCanonical => .inr (.inr (.inr (.inr .isCanonical)))
    | .sigSign => .inr (.inr (.inr (.inr .sigSign)))
    | .sigVerify => .inr (.inr (.inr (.inr .sigVerify)))
    | .kemKeyGen => .inr (.inr (.inr (.inr .kemKeyGen)))
    | .kemEncaps => .inr (.inr (.inr (.inr .kemEncaps)))
    | .kemDecaps => .inr (.inr (.inr (.inr .kemDecaps)))
    | .hkdfDerive96 => .inr (.inr (.inr (.inr .hkdfDerive96)))
    | .sessionKeyPairGen => .inr (.inr (.inl .sessionKeyPairGen))
    | .sessionRootCreateChain => .inr (.inr (.inl .sessionRootCreateChain))
    | .chainStep => .inr (.inr (.inl .chainStep))
    | .deriveMsgKeys => .inr (.inr (.inl .deriveMsgKeys))
    | .aes256CbcEnc => .inr (.inr (.inl .aes256CbcEnc))
    | .aes256CbcDec => .inr (.inr (.inl .aes256CbcDec))
    | .signalMsgEncode => .inr (.inr (.inl .signalMsgEncode))
    | .signalMsgVerifyMac => .inr (.inr (.inl .signalMsgVerifyMac))
    | .spqrV1InitOp => .inr (.inr (.inr (.inl .spqrV1InitOp)))
    | .spqrNegotiateInit => .inr (.inr (.inr (.inl .spqrNegotiateInit)))
    | .spqrBraidSend => .inr (.inr (.inr (.inl .spqrBraidSend)))
    | .spqrBraidRecv => .inr (.inr (.inr (.inl .spqrBraidRecv)))
    | .spqrChainFromVn => .inr (.inr (.inr (.inl .spqrChainFromVn)))
    | .spqrChainAddEpoch => .inr (.inr (.inr (.inl .spqrChainAddEpoch)))
    | .spqrChainNextKey => .inr (.inr (.inr (.inl .spqrChainNextKey)))

def b1103E2ECost (ℓ : ℕ) : B1103PureOp ⊕ (AtomicCurveCheckOp ⊕ B1103CryptoOp) → ℕ
  | .inl o => o.cost ℓ
  | .inr (.inl .decEncCheck) => 8
  | .inr (.inl .checkRatchetKeyOnCurve) => ℓ / 32 + 24
  | .inr (.inr c) => c.cost ℓ

theorem ιE2EOp_cost_eq (ℓ : ℕ) {Pt : Type} (P : SignalPqxdh.Primitives) (C : Crypto)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (o : B1103PureOp ⊕ (AtomicCurveCheckOp ⊕ B1103CryptoOp)) :
    (atomicE2EOps ℓ P C K decT encT).cost (ιE2EOp o) = b1103E2ECost ℓ o := by
  rcases o with o | (cc | c)
  · cases o <;> rfl
  · cases cc <;> rfl
  · cases c <;> rfl

end Baseline1103

end Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
