/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.IoHonest -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.IoCapTables -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.AtomicSessionIoFacts -- proof-setup: allow-public-import

/-!
# Honest-time table facts for the proof-side E2E tables (`e2eSig` family)

Discharges the honest-time obligations `SigIoCapSound (e2eSig ℓ)`, `OpsNoTbl`, and `IoHonest` for
the proof-internal E2E composition tables (`e2eOps`, `e2eAdapterOps`, `e2eKeyIndTargetIface`,
`e2eSessionTargetIface`, `e2eAdapterIface`, `e2eGameCodec`, `e2eAdapterCodec`) via the width-free
polynomial certificates of `IoCapTables` at coefficient `682`. The E2E sort profile
(`e2eIoCoef`, `e2eIoDeg`) mirrors `atomicIoCoef`/`atomicIoDeg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.E2ETablesIoHonest

open ReductionDsl (Ty Ops Iface GameCodec SigIoCapSound OpsNoTbl IoHonest SigIoPoly OpsIoPoly
  IfaceIoPoly CodecIoPoly)
open scoped ReductionDsl
open CryptoVerification.E2E.Costed (E2ESort E2EUnifBase E2EPureOp E2ECurveCheckOp E2ECryptoOp
  e2eSig e2eSamplers e2ePureOps e2eCurveCheckOps e2eCryptoOps e2ePrimOps e2eAdapterOps e2eOps
  e2eKeyIndTargetIface e2eSessionTargetIface e2eAdapterIface e2eGameCodec e2eAdapterCodec)
open CryptoGames.LibsignalSession (Crypto PublicKey)

/-! ## Signature -/

/-- Coefficient profile of `E2ESort.ioCap` (mirrors `atomicIoCoef`). -/
@[expose] def e2eIoCoef : E2ESort → ℕ
  | .pbytes w | .bytes w => ((w : ℕ) + 31) / 32 + 2
  | .bv512 | .pk | .idKey => 2
  | .ghostSt => 64
  | .binSt => 8
  | _ => 1

/-- Degree profile of `E2ESort.ioCap` (mirrors `atomicIoDeg`). -/
@[expose] def e2eIoDeg : E2ESort → ℕ
  | .pbytes _ | .bytes _ | .plain | .fin _ => 1
  | .ghostSt => 3
  | .binSt => 2
  | _ => 0

/-- The proof-side E2E signature's static I/O caps are sound. -/
theorem e2eSig_ioCapSound (ℓ : ℕ) : SigIoCapSound (e2eSig ℓ) := by
  intro b x W h
  cases b with
  | pbytes w | bytes w =>
    change (x.length + w - 1) / w ≤ W at h
    change (x.length + 31) / 32 + 1 ≤ (w * W + 31) / 32 + 1
    have hw := w.pos
    have hlt := (Nat.div_lt_iff_lt_mul hw).1 (Nat.lt_succ_of_le h)
    have e : W.succ * (w : ℕ) = (w : ℕ) * W + w := by rw [Nat.succ_mul, Nat.mul_comm]
    rw [e] at hlt
    have hlen : x.length ≤ (w : ℕ) * W := by omega
    have := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right hlen 31)
    omega
  | fin n =>
    change max 1 (ReductionDsl.bits x.val) ≤ W at h
    change ReductionDsl.bits x.val / 256 + 1 ≤ W / 256 + 1
    have := le_of_max_le_right h
    omega
  | plain =>
    change ℓ / 32 + 1 ≤ W at h
    change ℓ / 32 + 1 ≤ W + 1
    omega
  | ghostSt => exact ReductionDsl.ghostStIo_le x h
  | binSt => exact ReductionDsl.binStIo_le x h
  | _ => exact le_rfl

theorem e2eSig_ioPoly (ℓ : ℕ) : SigIoPoly (e2eSig ℓ) e2eIoCoef e2eIoDeg := by
  intro b W
  cases b with
  | pbytes w | bytes w =>
    change (w * W + 31) / 32 + 1 ≤ (((w : ℕ) + 31) / 32 + 2) * (W + 1) ^ 1
    have hq : (w : ℕ) ≤ 32 * (((w : ℕ) + 31) / 32) := by omega
    have h1 := Nat.mul_le_mul_right W hq
    have e1 : 32 * (((w : ℕ) + 31) / 32) * W = 32 * ((((w : ℕ) + 31) / 32) * W) := by ring
    have e2 : (((w : ℕ) + 31) / 32 + 2) * (W + 1) ^ 1 =
        (((w : ℕ) + 31) / 32) * W + ((w : ℕ) + 31) / 32 + 2 * W + 2 := by ring
    rw [e2]; omega
  | plain => change W + 1 ≤ 1 * (W + 1) ^ 1; simp
  | fin n => change W / 256 + 1 ≤ 1 * (W + 1) ^ 1; simp; omega
  | ghostSt => exact le_rfl
  | binSt => exact le_rfl
  | _ => simp [CryptoVerification.E2E.Costed.E2ESort.ioCap, e2eIoCoef, e2eIoDeg]

/-! ## Operator tables -/

theorem e2ePureOps_ioPoly (ℓ : ℕ) : OpsIoPoly (e2ePureOps ℓ) e2eIoCoef e2eIoDeg 682 := by
  intro o
  cases o <;>
    simp only [E2EPureOp.cost, Ty.ioCoef, Ty.ioDeg, e2eIoCoef, e2eIoDeg, PNat.add_coe,
      PNat.val_ofNat] <;>
    pnat_pos <;> omega

theorem e2ePureOps_noTbl (ℓ : ℕ) : OpsNoTbl (e2ePureOps ℓ) := by
  intro o
  cases o <;> exact ⟨rfl, rfl⟩

theorem e2eCurveCheckOps_ioPoly (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) : OpsIoPoly (e2eCurveCheckOps ℓ decT encT) e2eIoCoef e2eIoDeg 682 := by
  intro o
  cases o <;> simp only [Ty.ioCoef, Ty.ioDeg, e2eIoCoef, e2eIoDeg, PNat.val_ofNat] <;> omega

theorem e2eCurveCheckOps_noTbl (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) : OpsNoTbl (e2eCurveCheckOps ℓ decT encT) := by
  intro o
  cases o <;> exact ⟨rfl, rfl⟩

theorem e2eCryptoOps_ioPoly (ℓ : ℕ) (P : SignalPqxdh.Primitives) (C : Crypto)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem) :
    OpsIoPoly (e2eCryptoOps ℓ P C K) e2eIoCoef e2eIoDeg 682 := by
  intro o
  cases o <;>
    simp only [E2ECryptoOp.cost, Ty.ioCoef, Ty.ioDeg, e2eIoCoef, e2eIoDeg, PNat.val_ofNat] <;>
    omega

theorem e2eCryptoOps_noTbl (ℓ : ℕ) (P : SignalPqxdh.Primitives) (C : Crypto)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem) : OpsNoTbl (e2eCryptoOps ℓ P C K) := by
  intro o
  cases o <;> exact ⟨rfl, rfl⟩

theorem e2eOps_ioPoly (ℓ : ℕ) {Pt : Type} (P : SignalPqxdh.Primitives) (C : Crypto)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) : OpsIoPoly (e2eOps ℓ P C K decT encT) e2eIoCoef e2eIoDeg 682 :=
  ReductionDsl.OpsIoPoly.sum (e2ePureOps_ioPoly ℓ)
    (ReductionDsl.OpsIoPoly.sum (e2eCurveCheckOps_ioPoly ℓ decT encT) (e2eCryptoOps_ioPoly ℓ P C K))

theorem e2eOps_noTbl (ℓ : ℕ) {Pt : Type} (P : SignalPqxdh.Primitives) (C : Crypto)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) : OpsNoTbl (e2eOps ℓ P C K decT encT) :=
  ReductionDsl.OpsNoTbl.sum (e2ePureOps_noTbl ℓ)
    (ReductionDsl.OpsNoTbl.sum (e2eCurveCheckOps_noTbl ℓ decT encT) (e2eCryptoOps_noTbl ℓ P C K))

theorem e2eAdapterOps_ioPoly (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) : OpsIoPoly (e2eAdapterOps ℓ decT encT) e2eIoCoef e2eIoDeg 682 :=
  ReductionDsl.OpsIoPoly.sum (e2ePureOps_ioPoly ℓ) (e2eCurveCheckOps_ioPoly ℓ decT encT)

theorem e2eAdapterOps_noTbl (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) : OpsNoTbl (e2eAdapterOps ℓ decT encT) :=
  ReductionDsl.OpsNoTbl.sum (e2ePureOps_noTbl ℓ) (e2eCurveCheckOps_noTbl ℓ decT encT)

/-! ## Samplers, interfaces, and codecs -/

theorem e2eSamplers_ioPoly (ℓ : ℕ) (s : (e2eSamplers ℓ).Samp) :
    ((e2eSamplers ℓ).sDom s).ioDeg e2eIoDeg ≤ 4 ∧ ((e2eSamplers ℓ).sTy s).ioDeg e2eIoDeg ≤ 4 ∧
      ((e2eSamplers ℓ).sDom s).ioCoef e2eIoCoef + ((e2eSamplers ℓ).sTy s).ioCoef e2eIoCoef ≤
        682 * ((e2eSamplers ℓ).sCost s + 2) := by
  rcases s with _ | _ | b <;> try cases b
  all_goals simp [Ty.ioCoef, Ty.ioDeg, e2eIoCoef, e2eIoDeg, E2EUnifBase.sort] <;> omega

theorem e2eKeyIndTargetIface_ioPoly (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    IfaceIoPoly (e2eKeyIndTargetIface S ℓ) e2eIoCoef e2eIoDeg 682 := by
  refine ⟨fun g => ?_, fun s => e2eSamplers_ioPoly ℓ s⟩
  cases g
  simp only [Ty.ioCoef, Ty.ioDeg, e2eIoCoef, e2eIoDeg, PNat.val_ofNat]
  omega

theorem e2eSessionTargetIface_ioPoly (ℓ : ℕ) :
    IfaceIoPoly (e2eSessionTargetIface ℓ) e2eIoCoef e2eIoDeg 682 := by
  refine ⟨fun g => ?_, fun s => e2eSamplers_ioPoly ℓ s⟩
  cases g <;> simp only [Ty.ioCoef, Ty.ioDeg, e2eIoCoef, e2eIoDeg, PNat.val_ofNat] <;> omega

theorem e2eAdapterIface_ioPoly (S : SignalPqxdh.Setup) (ℓ : ℕ) {Ctl : Type}
    (mkStart : SignalPqxdh.SessionId S → Ctl) :
    IfaceIoPoly (e2eAdapterIface S ℓ mkStart) e2eIoCoef e2eIoDeg 682 := by
  refine ⟨fun g => ?_, fun s => e2eSamplers_ioPoly ℓ s⟩
  cases g <;> simp only [Ty.ioCoef, Ty.ioDeg, e2eIoCoef, e2eIoDeg, PNat.val_ofNat] <;> omega

theorem e2eGameCodec_ioPoly (S : SignalPqxdh.Setup) (ℓ : ℕ) {Ctl : Type}
    (unStart : Ctl → SignalPqxdh.SessionId S) :
    CodecIoPoly (e2eGameCodec S ℓ unStart) e2eIoCoef e2eIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg, e2eIoCoef, e2eIoDeg]

theorem e2eAdapterCodec_ioPoly (S : SignalPqxdh.Setup) (ℓ : ℕ) {Ctl : Type}
    (unStart : Ctl → SignalPqxdh.SessionId S) :
    CodecIoPoly (e2eAdapterCodec S ℓ unStart) e2eIoCoef e2eIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg, e2eIoCoef, e2eIoDeg]

/-! ## `IoHonest` for the E2E composition and adapter triples -/

/-- Honest-time table hypothesis for `R_e2e.kindRed`: `e2eOps` × `e2eKeyIndTargetIface` ×
`e2eGameCodec`. -/
theorem e2eKeyInd_ioHonest (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) {Ctl : Type}
    (unStart : Ctl → SignalPqxdh.SessionId S) :
    IoHonest (e2eOps ℓ P C K decT encT) (e2eKeyIndTargetIface S ℓ) (e2eGameCodec S ℓ unStart) :=
  ReductionDsl.IoHonest.of_poly (e2eSig_ioPoly ℓ) (e2eOps_ioPoly ℓ P C K decT encT)
    (e2eKeyIndTargetIface_ioPoly S ℓ) (e2eGameCodec_ioPoly S ℓ unStart)

/-- Honest-time table hypothesis for `R_e2e.prefixRed k`: `e2eOps` × `e2eSessionTargetIface` ×
`e2eGameCodec`. -/
theorem e2eSession_ioHonest (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) {Ctl : Type}
    (unStart : Ctl → SignalPqxdh.SessionId S) :
    IoHonest (e2eOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ) (e2eGameCodec S ℓ unStart) :=
  ReductionDsl.IoHonest.of_poly (e2eSig_ioPoly ℓ) (e2eOps_ioPoly ℓ P C K decT encT)
    (e2eSessionTargetIface_ioPoly ℓ) (e2eGameCodec_ioPoly S ℓ unStart)

/-- Honest-time table hypothesis for `L_bh`: `e2eAdapterOps` × `e2eAdapterIface` ×
`e2eAdapterCodec`. -/
theorem e2eAdapter_ioHonest (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) {Ctl : Type}
    (mkStart : SignalPqxdh.SessionId S → Ctl) (unStart : Ctl → SignalPqxdh.SessionId S) :
    IoHonest (e2eAdapterOps ℓ decT encT) (e2eAdapterIface S ℓ mkStart)
      (e2eAdapterCodec S ℓ unStart) :=
  ReductionDsl.IoHonest.of_poly (e2eSig_ioPoly ℓ) (e2eAdapterOps_ioPoly ℓ decT encT)
    (e2eAdapterIface_ioPoly S ℓ mkStart) (e2eAdapterCodec_ioPoly S ℓ unStart)

/-! ## Atomic-signature E2E interfaces and codecs (`ReductionDsl.e2e*` over `atomicSig`) -/

section Atomic

open ReductionDsl (atomicSig atomicIoCoef atomicIoDeg atomicE2EOps atomicAdapterOps)

theorem atomicE2EKeyIndIface_ioPoly (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) :
    IfaceIoPoly (ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, fun s => ReductionDsl.atomicBaseSamplers_ioPoly ℓ Pt s⟩
  cases g
  simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.val_ofNat]
  omega

theorem atomicE2ESessionIface_ioPoly (ℓ : ℕ) (Pt : Type) :
    IfaceIoPoly (ReductionDsl.e2eSessionTargetIface ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, fun s => ReductionDsl.atomicBaseSamplers_ioPoly ℓ Pt s⟩
  cases g <;> simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.val_ofNat] <;> omega

theorem atomicE2EAdapterIface_ioPoly (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) {Ctl : Type}
    (mkStart : SignalPqxdh.SessionId S → Ctl) :
    IfaceIoPoly (ReductionDsl.e2eAdapterIface S ℓ Pt mkStart) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, fun s => ReductionDsl.atomicBaseSamplers_ioPoly ℓ Pt s⟩
  cases g <;> simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.val_ofNat] <;> omega

theorem atomicE2EGameCodec_ioPoly (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) {Ctl : Type}
    (unStart : Ctl → SignalPqxdh.SessionId S) :
    CodecIoPoly (ReductionDsl.e2eGameCodec S ℓ Pt unStart) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem atomicE2EAdapterCodec_ioPoly (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) {Ctl : Type}
    (unStart : Ctl → SignalPqxdh.SessionId S) :
    CodecIoPoly (ReductionDsl.e2eAdapterCodec S ℓ Pt unStart) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

/-- Honest-time table hypothesis for the atomic `R_e2e.kindRed`: `atomicE2EOps` ×
`ReductionDsl.e2eKeyIndTargetIface` × `ReductionDsl.e2eGameCodec`. -/
theorem e2eKeyIndAtomic_ioHonest (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) {Ctl : Type}
    (unStart : Ctl → SignalPqxdh.SessionId S) :
    IoHonest (atomicE2EOps ℓ P C K decT encT) (ReductionDsl.e2eKeyIndTargetIface S ℓ Pt)
      (ReductionDsl.e2eGameCodec S ℓ Pt unStart) :=
  ReductionDsl.IoHonest.of_poly (ReductionDsl.atomicSig_ioPoly ℓ Pt)
    (ReductionDsl.atomicE2EOps_ioPoly ℓ P C K decT encT) (atomicE2EKeyIndIface_ioPoly S ℓ Pt)
    (atomicE2EGameCodec_ioPoly S ℓ Pt unStart)

/-- Honest-time table hypothesis for the atomic `R_e2e.prefixRed k`: `atomicE2EOps` ×
`ReductionDsl.e2eSessionTargetIface` × `ReductionDsl.e2eGameCodec`. -/
theorem e2eSessionAtomic_ioHonest (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) {Ctl : Type}
    (unStart : Ctl → SignalPqxdh.SessionId S) :
    IoHonest (atomicE2EOps ℓ P C K decT encT) (ReductionDsl.e2eSessionTargetIface ℓ Pt)
      (ReductionDsl.e2eGameCodec S ℓ Pt unStart) :=
  ReductionDsl.IoHonest.of_poly (ReductionDsl.atomicSig_ioPoly ℓ Pt)
    (ReductionDsl.atomicE2EOps_ioPoly ℓ P C K decT encT) (atomicE2ESessionIface_ioPoly ℓ Pt)
    (atomicE2EGameCodec_ioPoly S ℓ Pt unStart)

/-- Honest-time table hypothesis for the atomic `L_bh`: `atomicAdapterOps` ×
`ReductionDsl.e2eAdapterIface` × `ReductionDsl.e2eAdapterCodec`. -/
theorem e2eAdapterAtomic_ioHonest (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) {Ctl : Type}
    (mkStart : SignalPqxdh.SessionId S → Ctl) (unStart : Ctl → SignalPqxdh.SessionId S) :
    IoHonest (atomicAdapterOps ℓ decT encT) (ReductionDsl.e2eAdapterIface S ℓ Pt mkStart)
      (ReductionDsl.e2eAdapterCodec S ℓ Pt unStart) :=
  ReductionDsl.IoHonest.of_poly (ReductionDsl.atomicSig_ioPoly ℓ Pt)
    (ReductionDsl.atomicAdapterOps_ioPoly ℓ decT encT) (atomicE2EAdapterIface_ioPoly S ℓ Pt mkStart)
    (atomicE2EAdapterCodec_ioPoly S ℓ Pt unStart)

end Atomic

end Computational.Proofs.E2E.Dsl.E2ETablesIoHonest
