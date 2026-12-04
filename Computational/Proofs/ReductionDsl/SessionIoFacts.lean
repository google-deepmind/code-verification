/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.AtomicSessionIoFacts

/-!
# `IoHonest` facts for the ACD19 / session target tables

Interface and codec certificates (atomic profile, coefficient `682`) for the session-level target
interfaces (`coinOnlyIface`, `extractPtPrf(Base)Iface`, `fig8SmIface`, `fig8SmIfaceDF`,
`ckaTargetIface`, `prngTargetIface`, `fsaeadHeaderIface`) and codecs (`e2eSessionCodec`,
`fig8SmCodecDF`, `extractPtPrfCodec`), and the resulting `IoHonest` facts for every
`(Ops, Iface, Codec)` triple used by the session, Fig. 8, and point-PRF reductions.
-/

public section

namespace ReductionDsl

open scoped ReductionDsl
open CryptoVerification CryptoVerification.E2E CryptoGames Ratchet LibsignalInst LibsignalSession
open CKA

/-! ## Samplers -/

theorem atomicSamplers_ioPoly (ℓ : ℕ) (Pt : Type) [SampleableType Pt]
    (s : (atomicSamplers ℓ Pt).Samp) :
    ((atomicSamplers ℓ Pt).sDom s).ioDeg atomicIoDeg ≤ 4 ∧
      ((atomicSamplers ℓ Pt).sTy s).ioDeg atomicIoDeg ≤ 4 ∧
      ((atomicSamplers ℓ Pt).sDom s).ioCoef atomicIoCoef +
          ((atomicSamplers ℓ Pt).sTy s).ioCoef atomicIoCoef ≤
        682 * ((atomicSamplers ℓ Pt).sCost s + 2) := by
  rcases s with _ | _ | b <;> try cases b
  all_goals simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, AtomicUnifBase.sort] <;> omega

theorem atomicSamplers_noTbl (ℓ : ℕ) (Pt : Type) [SampleableType Pt]
    (s : (atomicSamplers ℓ Pt).Samp) :
    ((atomicSamplers ℓ Pt).sDom s).HasNoTbl = true ∧
      ((atomicSamplers ℓ Pt).sTy s).HasNoTbl = true := by
  rcases s with _ | _ | b <;> try cases b
  all_goals exact ⟨rfl, rfl⟩

theorem atomicBaseSamplers_noTbl (ℓ : ℕ) (Pt : Type) (s : (atomicBaseSamplers ℓ Pt).Samp) :
    ((atomicBaseSamplers ℓ Pt).sDom s).HasNoTbl = true ∧
      ((atomicBaseSamplers ℓ Pt).sTy s).HasNoTbl = true := by
  rcases s with _ | _ | b <;> try cases b
  all_goals exact ⟨rfl, rfl⟩

/-! ## Interfaces -/

theorem coinOnlyIface_ioPoly (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    IfaceIoPoly (coinOnlyIface ℓ Pt) atomicIoCoef atomicIoDeg 682 :=
  ⟨fun g => g.elim, atomicSamplers_ioPoly ℓ Pt⟩

theorem coinOnlyIface_noTbl (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    IfaceNoTbl (coinOnlyIface ℓ Pt) :=
  ⟨fun g => g.elim, atomicSamplers_noTbl ℓ Pt⟩

theorem extractPtPrfIface_ioPoly (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    IfaceIoPoly (extractPtPrfIface ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun _ => ?_, atomicSamplers_ioPoly ℓ Pt⟩
  simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem extractPtPrfIface_noTbl (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    IfaceNoTbl (extractPtPrfIface ℓ Pt) :=
  ⟨fun _ => ⟨rfl, rfl⟩, atomicSamplers_noTbl ℓ Pt⟩

theorem extractPtPrfBaseIface_ioPoly (ℓ : ℕ) (Pt : Type) :
    IfaceIoPoly (extractPtPrfBaseIface ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun _ => ?_, atomicBaseSamplers_ioPoly ℓ Pt⟩
  simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem extractPtPrfBaseIface_noTbl (ℓ : ℕ) (Pt : Type) :
    IfaceNoTbl (extractPtPrfBaseIface ℓ Pt) :=
  ⟨fun _ => ⟨rfl, rfl⟩, atomicBaseSamplers_noTbl ℓ Pt⟩

theorem fig8SmIface_ioPoly (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    IfaceIoPoly (fig8SmIface ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, atomicSamplers_ioPoly ℓ Pt⟩
  cases g <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg] <;> omega

/-- **Not** `IfaceNoTbl`: the corruption oracle `.cr` returns `fig8StT`, whose receiver-state
component is a `.tbl` node (charged `0` by `Ty.ioCap`). -/
theorem fig8SmIface_not_noTbl (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    ¬ IfaceNoTbl (fig8SmIface ℓ Pt) := fun h => by
  have := (h.1 SMTag.cr).2
  simp [Ty.HasNoTbl] at this

theorem fig8SmIfaceDF_ioPoly (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    IfaceIoPoly (fig8SmIfaceDF ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, atomicSamplers_ioPoly ℓ Pt⟩
  cases g <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg] <;> omega

/-- **Not** `IfaceNoTbl`: the corruption oracle `.cr` returns `fig8StT`, whose receiver-state
component is a `.tbl` node (charged `0` by `Ty.ioCap`). -/
theorem fig8SmIfaceDF_not_noTbl (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    ¬ IfaceNoTbl (fig8SmIfaceDF ℓ Pt) := fun h => by
  have := (h.1 SMTagDF.cr).2
  simp [Ty.HasNoTbl] at this

theorem ckaTargetIface_ioPoly (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    IfaceIoPoly (ckaTargetIface ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, atomicSamplers_ioPoly ℓ Pt⟩
  cases g <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem ckaTargetIface_noTbl (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    IfaceNoTbl (ckaTargetIface ℓ Pt) :=
  ⟨fun g => by cases g <;> exact ⟨rfl, rfl⟩, atomicSamplers_noTbl ℓ Pt⟩

theorem prngTargetIface_ioPoly (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    IfaceIoPoly (prngTargetIface ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, atomicSamplers_ioPoly ℓ Pt⟩
  cases g <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem prngTargetIface_noTbl (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    IfaceNoTbl (prngTargetIface ℓ Pt) :=
  ⟨fun g => by cases g <;> exact ⟨rfl, rfl⟩, atomicSamplers_noTbl ℓ Pt⟩

theorem fsaeadHeaderIface_ioPoly (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    IfaceIoPoly (fsaeadHeaderIface ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, atomicSamplers_ioPoly ℓ Pt⟩
  cases g <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg] <;> omega

theorem fsaeadHeaderIface_noTbl (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    IfaceNoTbl (fsaeadHeaderIface ℓ Pt) :=
  ⟨fun g => by cases g <;> exact ⟨rfl, rfl⟩, atomicSamplers_noTbl ℓ Pt⟩

/-! ## Codecs -/

theorem e2eSessionCodec_ioPoly (ℓ : ℕ) (Pt : Type) :
    CodecIoPoly (e2eSessionCodec ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem e2eSessionCodec_noTbl (ℓ : ℕ) (Pt : Type) : CodecNoTbl (e2eSessionCodec ℓ Pt) :=
  ⟨rfl, rfl⟩

theorem fig8SmCodecDF_ioPoly (ℓ : ℕ) (Pt : Type) :
    CodecIoPoly (fig8SmCodecDF ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

/-- **Not** `CodecNoTbl`: the response type contains `fig8StT`, which has a `.tbl` node. -/
theorem fig8SmCodecDF_not_noTbl (ℓ : ℕ) (Pt : Type) : ¬ CodecNoTbl (fig8SmCodecDF ℓ Pt) :=
  fun h => by
    have := h.2
    simp [Ty.HasNoTbl] at this

theorem fig8SmCodec_ioPoly (ℓ : ℕ) (Pt : Type) :
    CodecIoPoly (fig8SmCodec ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem extractPtPrfCodec_ioPoly (ℓ : ℕ) (Pt : Type) :
    CodecIoPoly (extractPtPrfCodec ℓ Pt) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg]

theorem extractPtPrfCodec_noTbl (ℓ : ℕ) (Pt : Type) : CodecNoTbl (extractPtPrfCodec ℓ Pt) :=
  ⟨rfl, rfl⟩

/-! ## `IoHonest`: `atomicSessionOps` with `e2eSessionCodec` -/

section Session

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto)
  (K : LibsignalSpqrV1.MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

theorem extractPtPrfIface_session_ioHonest :
    IoHonest (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (extractPtPrfIface ℓ Pt)
      (e2eSessionCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicSessionOps_ioPoly ℓ Pt C K Dh encPt encT decT lam)
    (extractPtPrfIface_ioPoly ℓ Pt) (e2eSessionCodec_ioPoly ℓ Pt)

theorem coinOnlyIface_session_ioHonest :
    IoHonest (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      (e2eSessionCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicSessionOps_ioPoly ℓ Pt C K Dh encPt encT decT lam)
    (coinOnlyIface_ioPoly ℓ Pt) (e2eSessionCodec_ioPoly ℓ Pt)

theorem fig8SmIface_session_ioHonest :
    IoHonest (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      (e2eSessionCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicSessionOps_ioPoly ℓ Pt C K Dh encPt encT decT lam)
    (fig8SmIface_ioPoly ℓ Pt) (e2eSessionCodec_ioPoly ℓ Pt)

theorem fig8SmIfaceDF_session_ioHonest :
    IoHonest (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt)
      (e2eSessionCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicSessionOps_ioPoly ℓ Pt C K Dh encPt encT decT lam)
    (fig8SmIfaceDF_ioPoly ℓ Pt) (e2eSessionCodec_ioPoly ℓ Pt)

end Session

/-! ## `IoHonest`: `atomicFig8Ops` with `fig8SmCodecDF` -/

section Fig8

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

theorem ckaTargetIface_ioHonest :
    IoHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ckaTargetIface ℓ Pt) (fig8SmCodecDF ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFig8Ops_ioPoly ℓ Pt C Dh encPt encT lam)
    (ckaTargetIface_ioPoly ℓ Pt) (fig8SmCodecDF_ioPoly ℓ Pt)

theorem prngTargetIface_ioHonest :
    IoHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt) (fig8SmCodecDF ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFig8Ops_ioPoly ℓ Pt C Dh encPt encT lam)
    (prngTargetIface_ioPoly ℓ Pt) (fig8SmCodecDF_ioPoly ℓ Pt)

theorem fsaeadHeaderIface_ioHonest :
    IoHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      (fig8SmCodecDF ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFig8Ops_ioPoly ℓ Pt C Dh encPt encT lam)
    (fsaeadHeaderIface_ioPoly ℓ Pt) (fig8SmCodecDF_ioPoly ℓ Pt)

theorem fig8SmIfaceDF_fig8_ioHonest :
    IoHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fig8SmIfaceDF ℓ Pt) (fig8SmCodecDF ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFig8Ops_ioPoly ℓ Pt C Dh encPt encT lam)
    (fig8SmIfaceDF_ioPoly ℓ Pt) (fig8SmCodecDF_ioPoly ℓ Pt)

end Fig8

/-! ## `IoHonest`: `atomicFig8Ops` with `fig8SmCodec` -/

section Fig8Sm

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

theorem fig8SmIface_sm_ioHonest :
    IoHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fig8SmIface ℓ Pt) (fig8SmCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFig8Ops_ioPoly ℓ Pt C Dh encPt encT lam)
    (fig8SmIface_ioPoly ℓ Pt) (fig8SmCodec_ioPoly ℓ Pt)

theorem ckaTargetIface_sm_ioHonest :
    IoHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ckaTargetIface ℓ Pt) (fig8SmCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFig8Ops_ioPoly ℓ Pt C Dh encPt encT lam)
    (ckaTargetIface_ioPoly ℓ Pt) (fig8SmCodec_ioPoly ℓ Pt)

theorem prngTargetIface_sm_ioHonest :
    IoHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt) (fig8SmCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFig8Ops_ioPoly ℓ Pt C Dh encPt encT lam)
    (prngTargetIface_ioPoly ℓ Pt) (fig8SmCodec_ioPoly ℓ Pt)

theorem fsaeadHeaderIface_sm_ioHonest :
    IoHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      (fig8SmCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicFig8Ops_ioPoly ℓ Pt C Dh encPt encT lam)
    (fsaeadHeaderIface_ioPoly ℓ Pt) (fig8SmCodec_ioPoly ℓ Pt)

end Fig8Sm

/-! ## `IoHonest`: `atomicPureOps` with the point-PRF codec -/

theorem extractPtPrfBaseIface_ioHonest (ℓ : ℕ) (Pt : Type) :
    IoHonest (atomicPureOps ℓ Pt) (extractPtPrfBaseIface ℓ Pt) (extractPtPrfCodec ℓ Pt) :=
  IoHonest.of_poly (atomicSig_ioPoly ℓ Pt) (atomicPureOps_ioPoly ℓ Pt)
    (extractPtPrfBaseIface_ioPoly ℓ Pt) (extractPtPrfCodec_ioPoly ℓ Pt)

end ReductionDsl

/-- Closes an `IoHonest` goal for the session / Fig. 8 / point-PRF `(Ops, Iface, Codec)` triples. -/
macro "session_io" : tactic => `(tactic| first
  | apply ReductionDsl.fig8SmIface_sm_ioHonest
  | apply ReductionDsl.ckaTargetIface_sm_ioHonest
  | apply ReductionDsl.prngTargetIface_sm_ioHonest
  | apply ReductionDsl.fsaeadHeaderIface_sm_ioHonest
  | apply ReductionDsl.ckaTargetIface_ioHonest
  | apply ReductionDsl.prngTargetIface_ioHonest
  | apply ReductionDsl.fsaeadHeaderIface_ioHonest
  | apply ReductionDsl.fig8SmIfaceDF_fig8_ioHonest
  | apply ReductionDsl.fig8SmIface_session_ioHonest
  | apply ReductionDsl.fig8SmIfaceDF_session_ioHonest
  | apply ReductionDsl.coinOnlyIface_session_ioHonest
  | apply ReductionDsl.extractPtPrfIface_session_ioHonest
  | apply ReductionDsl.extractPtPrfBaseIface_ioHonest)
