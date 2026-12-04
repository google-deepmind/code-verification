/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.IoCapTables

/-!
# I/O-cap certificates for the atomic session operator tables

`OpsIoPoly` (atomic profile, coefficient `682`) and `OpsNoTbl` for every atomic operator family
and for the composed tables `atomicAdapterOps`, `atomicFsOps`, `atomicFig8Ops`,
`atomicSessionOps`, and `atomicE2EOps`. Together with an interface and codec certificate these
give `IoHonest` through `IoHonest.of_poly`.
-/

public section

namespace ReductionDsl

open scoped ReductionDsl
open CryptoVerification CryptoVerification.E2E CryptoGames Ratchet LibsignalInst LibsignalSession CKA

/-! ## Leaf operator families -/

set_option linter.unusedSimpArgs false in
theorem atomicCurveCheckOps_ioPoly (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) :
    OpsIoPoly (atomicCurveCheckOps ℓ decT encT) atomicIoCoef atomicIoDeg 682 := by
  intro o
  cases o <;> simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.val_ofNat] <;>
    omega

theorem atomicCurveCheckOps_noTbl (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) : OpsNoTbl (atomicCurveCheckOps ℓ decT encT) := by
  intro o
  cases o <;> exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem atomicPtEncOps_ioPoly (ℓ : ℕ) {Pt : Type} (encT : Pt → PublicKey) :
    OpsIoPoly (atomicPtEncOps ℓ encT) atomicIoCoef atomicIoDeg 682 := by
  intro o
  cases o
  simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.val_ofNat]
  omega

theorem atomicPtEncOps_noTbl (ℓ : ℕ) {Pt : Type} (encT : Pt → PublicKey) :
    OpsNoTbl (atomicPtEncOps ℓ encT) := by
  intro o
  cases o
  exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem atomicPtDecOps_ioPoly (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) :
    OpsIoPoly (atomicPtDecOps ℓ decT) atomicIoCoef atomicIoDeg 682 := by
  intro o
  cases o
  simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.val_ofNat]
  omega

theorem atomicPtDecOps_noTbl (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) :
    OpsNoTbl (atomicPtDecOps ℓ decT) := by
  intro o
  cases o
  exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem atomicSymOps_ioPoly (ℓ : ℕ) (Pt : Type) (C : Crypto) :
    OpsIoPoly (atomicSymOps ℓ Pt C) atomicIoCoef atomicIoDeg 682 := by
  intro o
  cases o <;> simp only [AtomicSymOp.cost, Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg,
    PNat.val_ofNat] <;> pnat_pos <;> omega

theorem atomicSymOps_noTbl (ℓ : ℕ) (Pt : Type) (C : Crypto) : OpsNoTbl (atomicSymOps ℓ Pt C) := by
  intro o
  cases o <;> exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem atomicGroupOps_ioPoly (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (lam : Pt) :
    OpsIoPoly (atomicGroupOps ℓ Pt C Dh encPt lam) atomicIoCoef atomicIoDeg 682 := by
  intro o
  cases o <;> simp only [AtomicGroupOp.cost, Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg,
    PNat.val_ofNat] <;> omega

theorem atomicGroupOps_noTbl (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (lam : Pt) :
    OpsNoTbl (atomicGroupOps ℓ Pt C Dh encPt lam) := by
  intro o
  cases o <;> exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem atomicSpqrKemOps_ioPoly (ℓ : ℕ) (Pt : Type) (C : Crypto) (K : LibsignalSpqrV1.MlKem) :
    OpsIoPoly (atomicSpqrKemOps ℓ Pt C K) atomicIoCoef atomicIoDeg 682 := by
  intro o
  cases o <;> simp only [AtomicSpqrKemOp.cost, Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg,
    PNat.val_ofNat] <;> omega

theorem atomicSpqrKemOps_noTbl (ℓ : ℕ) (Pt : Type) (C : Crypto) (K : LibsignalSpqrV1.MlKem) :
    OpsNoTbl (atomicSpqrKemOps ℓ Pt C K) := by
  intro o
  cases o <;> exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem atomicPqxdhOps_ioPoly (ℓ : ℕ) (Pt : Type) (P : SignalPqxdh.Primitives) :
    OpsIoPoly (atomicPqxdhOps ℓ Pt P) atomicIoCoef atomicIoDeg 682 := by
  intro o
  cases o <;> simp only [AtomicPqxdhOp.cost, Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg,
    PNat.val_ofNat] <;> omega

theorem atomicPqxdhOps_noTbl (ℓ : ℕ) (Pt : Type) (P : SignalPqxdh.Primitives) :
    OpsNoTbl (atomicPqxdhOps ℓ Pt P) := by
  intro o
  cases o <;> exact ⟨rfl, rfl⟩

/-! ## Composed tables -/

theorem atomicAdapterOps_ioPoly (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) :
    OpsIoPoly (atomicAdapterOps ℓ decT encT) atomicIoCoef atomicIoDeg 682 :=
  (atomicPureOps_ioPoly ℓ Pt).sum (atomicCurveCheckOps_ioPoly ℓ decT encT)

theorem atomicAdapterOps_noTbl (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) : OpsNoTbl (atomicAdapterOps ℓ decT encT) :=
  (atomicPureOps_noTbl ℓ Pt).sum (atomicCurveCheckOps_noTbl ℓ decT encT)

theorem atomicFsOps_ioPoly (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :
    OpsIoPoly (atomicFsOps ℓ Pt C encT) atomicIoCoef atomicIoDeg 682 :=
  (atomicPureOps_ioPoly ℓ Pt).sum ((atomicPtEncOps_ioPoly ℓ encT).sum (atomicSymOps_ioPoly ℓ Pt C))

theorem atomicFsOps_noTbl (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :
    OpsNoTbl (atomicFsOps ℓ Pt C encT) :=
  (atomicPureOps_noTbl ℓ Pt).sum ((atomicPtEncOps_noTbl ℓ encT).sum (atomicSymOps_noTbl ℓ Pt C))

theorem atomicFig8Ops_ioPoly (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    OpsIoPoly (atomicFig8Ops ℓ Pt C Dh encPt encT lam) atomicIoCoef atomicIoDeg 682 :=
  (atomicFsOps_ioPoly ℓ Pt C encT).sum (atomicGroupOps_ioPoly ℓ Pt C Dh encPt lam)

theorem atomicFig8Ops_noTbl (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    OpsNoTbl (atomicFig8Ops ℓ Pt C Dh encPt encT lam) :=
  (atomicFsOps_noTbl ℓ Pt C encT).sum (atomicGroupOps_noTbl ℓ Pt C Dh encPt lam)

theorem atomicSessionOps_ioPoly (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (K : LibsignalSpqrV1.MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OpsIoPoly (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) atomicIoCoef atomicIoDeg 682 :=
  ((atomicFig8Ops_ioPoly ℓ Pt C Dh encPt encT lam).sum
      ((atomicPtDecOps_ioPoly ℓ decT).sum (atomicCurveCheckOps_ioPoly ℓ decT encT))).sum
    (atomicSpqrKemOps_ioPoly ℓ Pt C K)

theorem atomicSessionOps_noTbl (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (K : LibsignalSpqrV1.MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OpsNoTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  ((atomicFig8Ops_noTbl ℓ Pt C Dh encPt encT lam).sum
      ((atomicPtDecOps_noTbl ℓ decT).sum (atomicCurveCheckOps_noTbl ℓ decT encT))).sum
    (atomicSpqrKemOps_noTbl ℓ Pt C K)

theorem atomicE2EOps_ioPoly (ℓ : ℕ) {Pt : Type} (P : SignalPqxdh.Primitives) (C : Crypto)
    (K : LibsignalSpqrV1.MlKem) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpsIoPoly (atomicE2EOps ℓ P C K decT encT) atomicIoCoef atomicIoDeg 682 :=
  (atomicAdapterOps_ioPoly ℓ decT encT).sum
    (((atomicPtEncOps_ioPoly ℓ encT).sum (atomicPtDecOps_ioPoly ℓ decT)).sum
      ((atomicSymOps_ioPoly ℓ Pt C).sum
        ((atomicSpqrKemOps_ioPoly ℓ Pt C K).sum (atomicPqxdhOps_ioPoly ℓ Pt P))))

theorem atomicE2EOps_noTbl (ℓ : ℕ) {Pt : Type} (P : SignalPqxdh.Primitives) (C : Crypto)
    (K : LibsignalSpqrV1.MlKem) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpsNoTbl (atomicE2EOps ℓ P C K decT encT) :=
  (atomicAdapterOps_noTbl ℓ decT encT).sum
    (((atomicPtEncOps_noTbl ℓ encT).sum (atomicPtDecOps_noTbl ℓ decT)).sum
      ((atomicSymOps_noTbl ℓ Pt C).sum
        ((atomicSpqrKemOps_noTbl ℓ Pt C K).sum (atomicPqxdhOps_noTbl ℓ Pt P))))

end ReductionDsl
