/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SessionIoFacts

/-!
# `IoHonest` facts for the FS-AEAD and SPK reduction tables

Interface and codec certificates (atomic profile, coefficient `682`) for the FS-AEAD target
interfaces (`coinOnlyBaseIface`, `saltPrfTargetIface`, `wireOtccaTargetIface`,
`slotOtccaTargetIface`, `fsaeadPubTargetIface`) and codecs (`slotOtccaCodec`, `fsaeadPubCodec`,
`fsaeadRatchetCodec`), and the `IoHonest` facts for every `(Ops, Iface, Codec)` triple used by
`FsCostedReds` and `SpkCostedReds`.
-/

public section

namespace ReductionDsl

open scoped ReductionDsl
open CryptoVerification CryptoVerification.E2E CryptoGames Ratchet LibsignalInst LibsignalSession
open CKA

/-! ## Interfaces -/

theorem coinOnlyBaseIface_ioPoly (ℓ : ℕ) (Pt : Type) :
    IfaceIoPoly (coinOnlyBaseIface ℓ Pt) atomicIoCoef atomicIoDeg 682 :=
  ⟨fun g => g.elim, atomicBaseSamplers_ioPoly ℓ Pt⟩

theorem coinOnlyBaseIface_noTbl (ℓ : ℕ) (Pt : Type) : IfaceNoTbl (coinOnlyBaseIface ℓ Pt) :=
  ⟨fun g => g.elim, atomicBaseSamplers_noTbl ℓ Pt⟩

theorem saltPrfTargetIface_ioPoly (ℓ : ℕ) (Pt : Type) :
    IfaceIoPoly (saltPrfTargetIface ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun _ => ?_, atomicBaseSamplers_ioPoly ℓ Pt⟩
  simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem saltPrfTargetIface_noTbl (ℓ : ℕ) (Pt : Type) : IfaceNoTbl (saltPrfTargetIface ℓ Pt) :=
  ⟨fun _ => ⟨rfl, rfl⟩, atomicBaseSamplers_noTbl ℓ Pt⟩

theorem wireOtccaTargetIface_ioPoly (ℓ : ℕ) (Pt : Type) :
    IfaceIoPoly (wireOtccaTargetIface ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, atomicBaseSamplers_ioPoly ℓ Pt⟩
  cases g <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg] <;> omega

theorem wireOtccaTargetIface_noTbl (ℓ : ℕ) (Pt : Type) :
    IfaceNoTbl (wireOtccaTargetIface ℓ Pt) :=
  ⟨fun g => by cases g <;> exact ⟨rfl, rfl⟩, atomicBaseSamplers_noTbl ℓ Pt⟩

theorem slotOtccaTargetIface_ioPoly (ℓ : ℕ) (Pt : Type) :
    IfaceIoPoly (slotOtccaTargetIface ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, atomicBaseSamplers_ioPoly ℓ Pt⟩
  cases g <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg] <;> omega

theorem slotOtccaTargetIface_noTbl (ℓ : ℕ) (Pt : Type) :
    IfaceNoTbl (slotOtccaTargetIface ℓ Pt) :=
  ⟨fun g => by cases g <;> exact ⟨rfl, rfl⟩, atomicBaseSamplers_noTbl ℓ Pt⟩

theorem fsaeadPubTargetIface_ioPoly (ℓ : ℕ) (Pt : Type) :
    IfaceIoPoly (fsaeadPubTargetIface ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, atomicBaseSamplers_ioPoly ℓ Pt⟩
  cases g <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg] <;> omega

theorem fsaeadPubTargetIface_noTbl (ℓ : ℕ) (Pt : Type) :
    IfaceNoTbl (fsaeadPubTargetIface ℓ Pt) :=
  ⟨fun g => by cases g <;> exact ⟨rfl, rfl⟩, atomicBaseSamplers_noTbl ℓ Pt⟩

/-! ## Codecs -/

theorem slotOtccaCodec_ioPoly (ℓ : ℕ) (Pt : Type) :
    CodecIoPoly (slotOtccaCodec ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem slotOtccaCodec_noTbl (ℓ : ℕ) (Pt : Type) : CodecNoTbl (slotOtccaCodec ℓ Pt) :=
  ⟨rfl, rfl⟩

theorem fsaeadPubCodec_ioPoly (ℓ : ℕ) (Pt : Type) :
    CodecIoPoly (fsaeadPubCodec ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem fsaeadPubCodec_noTbl (ℓ : ℕ) (Pt : Type) : CodecNoTbl (fsaeadPubCodec ℓ Pt) :=
  ⟨rfl, rfl⟩

theorem fsaeadRatchetCodec_ioPoly (ℓ : ℕ) (Pt : Type) :
    CodecIoPoly (fsaeadRatchetCodec ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem fsaeadRatchetCodec_noTbl (ℓ : ℕ) (Pt : Type) : CodecNoTbl (fsaeadRatchetCodec ℓ Pt) :=
  ⟨rfl, rfl⟩

/-! ## FS-AEAD reductions (`FsCostedReds`) -/

section Fs

variable (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey)

theorem fsPub_ioHonest :
    IoHonest (atomicFsOps ℓ Pt C encT) (fsaeadPubTargetIface ℓ Pt) (fsaeadPubCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFsOps_ioPoly ℓ Pt C encT)
    (fsaeadPubTargetIface_ioPoly ℓ Pt) (fsaeadPubCodec_ioPoly ℓ Pt)

theorem fsPrg_ioHonest :
    IoHonest (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) (fsaeadRatchetCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFsOps_ioPoly ℓ Pt C encT)
    (coinOnlyBaseIface_ioPoly ℓ Pt) (fsaeadRatchetCodec_ioPoly ℓ Pt)

theorem fsMulti_ioHonest :
    IoHonest (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) (fsaeadRatchetCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFsOps_ioPoly ℓ Pt C encT)
    (slotOtccaTargetIface_ioPoly ℓ Pt) (fsaeadRatchetCodec_ioPoly ℓ Pt)

theorem fsSlot_ioHonest :
    IoHonest (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) (slotOtccaCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFsOps_ioPoly ℓ Pt C encT)
    (slotOtccaTargetIface_ioPoly ℓ Pt) (slotOtccaCodec_ioPoly ℓ Pt)

theorem fsLSalt_ioHonest :
    IoHonest (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) (slotOtccaCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFsOps_ioPoly ℓ Pt C encT)
    (saltPrfTargetIface_ioPoly ℓ Pt) (slotOtccaCodec_ioPoly ℓ Pt)

theorem fsLWire_ioHonest :
    IoHonest (atomicFsOps ℓ Pt C encT) (wireOtccaTargetIface ℓ Pt) (slotOtccaCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFsOps_ioPoly ℓ Pt C encT)
    (wireOtccaTargetIface_ioPoly ℓ Pt) (slotOtccaCodec_ioPoly ℓ Pt)

end Fs

/-! ## SPK reductions (`SpkCostedReds`) -/

section Spk

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : LibsignalSpqrV1.MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

theorem spkExtract_ioHonest :
    IoHonest (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (extractPtPrfIface ℓ Pt)
      (e2eSessionCodec ℓ Pt) :=
  extractPtPrfIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam

theorem spkCoin_ioHonest :
    IoHonest (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      (e2eSessionCodec ℓ Pt) :=
  coinOnlyIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam

end Spk

end ReductionDsl
