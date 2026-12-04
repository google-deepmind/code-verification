/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.IoCapTables -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.IoHonest -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.E2E.CostedTables -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.Primitives.PRF.CostedTables -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.Primitives.PRG.CostedTables -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Size

/-!
# `IoHonest` facts for the unit-size SM / SPK-leak / PRF reduction tables

`smSig` and `prfSig` assign size `1` to every sort (default `io`/`ioCap`), so the unit profile
(`cf = 1`, `dg = 1`) certifies their caps. This file proves `SigIoCapSound`, `OpsNoTbl`, and the
`IoHonest` facts for the `(Ops, Iface, Codec)` triples of `spkLeakRedProg`, `hop2Prg/PrfRedKProg`
(`spkLeakSessionOps` with `e2ePrfIface`/`e2ePrgIface` and `e2eCodec`) and `spkLeakRedUProg`
(`prfConstantInputOps` with `prfIface` and `prfCodec` over `prfSig`).
-/

public section

namespace ReductionDsl

open CryptoGames CryptoGames.SM CryptoGames.PRF.Costed CryptoGames.PRG.Costed
open CryptoVerification.E2E.Costed
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Params PublicKey)
open CryptoVerification.E2E (Bytes)

/-- Unit I/O profile for unit-size signatures. -/
@[expose] def unitIoCoef {B : Type} : B → ℕ := fun _ => 1

/-- Unit I/O degree for unit-size signatures. -/
@[expose] def unitIoDeg {B : Type} : B → ℕ := fun _ => 1

/-! ## `smSig` -/

theorem smSig_ioCapSound (Key St St₂ Msg Coins RCoins C : Type) :
    SigIoCapSound (smSig Key St St₂ Msg Coins RCoins C) := by
  intro b x W h
  change 1 ≤ W at h
  change 1 + 1 ≤ W + 1
  omega

theorem smSig_ioPoly (Key St St₂ Msg Coins RCoins C : Type) :
    SigIoPoly (smSig Key St St₂ Msg Coins RCoins C) unitIoCoef unitIoDeg := by
  intro b W
  change W + 1 ≤ 1 * (W + 1) ^ 1
  simp

theorem smOps_ioPoly {Key St St₂ Msg Coins RCoins C : Type}
    (init : Party → Key → Option St) (send : St → Msg → Coins → Option (St × C))
    (receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)) (eqMsg : Msg → Msg → Bool)
    (eqCt : C → C → Bool) (blank : Msg → Msg) (injOK : C → Bool) (stOK : Party → St → Bool)
    (φ : St → Option St₂) :
    OpsIoPoly (smOps init send receive eqMsg eqCt blank injOK stOK φ) unitIoCoef unitIoDeg
      682 := by
  intro o
  cases o with
  | receive B =>
    have := one_le_bits B
    simp only [Ty.ioCoef, Ty.ioDeg, unitIoCoef, unitIoDeg]
    omega
  | _ => simp [Ty.ioCoef, Ty.ioDeg, unitIoCoef, unitIoDeg]

theorem smOps_noTbl {Key St St₂ Msg Coins RCoins C : Type}
    (init : Party → Key → Option St) (send : St → Msg → Coins → Option (St × C))
    (receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)) (eqMsg : Msg → Msg → Bool)
    (eqCt : C → C → Bool) (blank : Msg → Msg) (injOK : C → Bool) (stOK : Party → St → Bool)
    (φ : St → Option St₂) :
    OpsNoTbl (smOps init send receive eqMsg eqCt blank injOK stOK φ) := by
  intro o
  cases o <;> exact ⟨rfl, rfl⟩

theorem smCodec_ioPoly (Key St St₂ Msg Coins RCoins C : Type) (stSort : SMSort) :
    CodecIoPoly (smCodec Key St St₂ Msg Coins RCoins C stSort) unitIoCoef unitIoDeg 682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases stSort <;>
    simp [Ty.ioCoef, Ty.ioDeg, unitIoCoef, unitIoDeg]

/-! ## SPK-leak session tables -/

section SpkLeak

variable {Pt PQC : Type} [DecidableEq Pt] [Zero Pt]

theorem spkLeakSessionSig_ioCapSound (Pt : Type) (ℓ : ℕ) (PQC : Type) :
    SigIoCapSound (spkLeakSessionSig Pt ℓ PQC) :=
  smSig_ioCapSound _ _ _ _ _ _ _

theorem spkLeakOps_ioPoly (P : Params Bytes PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (s : BitVec 256) :
    OpsIoPoly (spkLeakOps P ℓ Dh encPt encT decT s) unitIoCoef unitIoDeg 682 := by
  intro o
  cases o with
  | stEpoch B =>
    have := one_le_bits B
    simp only [Ty.ioCoef, Ty.ioDeg, unitIoCoef, unitIoDeg]
    omega
  | tryDecryptWhisper B =>
    have := one_le_bits B
    simp only [Ty.ioCoef, Ty.ioDeg, unitIoCoef, unitIoDeg]
    omega
  | _ => simp [Ty.ioCoef, Ty.ioDeg, unitIoCoef, unitIoDeg]

theorem spkLeakOps_noTbl (P : Params Bytes PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (s : BitVec 256) : OpsNoTbl (spkLeakOps P ℓ Dh encPt encT decT s) := by
  intro o
  cases o <;> exact ⟨rfl, rfl⟩

theorem spkLeakSessionOps_ioPoly (P : Params Bytes PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (s : BitVec 256) :
    OpsIoPoly (spkLeakSessionOps P ℓ Dh encPt encT decT s) unitIoCoef unitIoDeg 682 :=
  OpsIoPoly.sum (smOps_ioPoly _ _ _ _ _ _ _ _ _) (spkLeakOps_ioPoly P ℓ Dh encPt encT decT s)

theorem spkLeakSessionOps_noTbl (P : Params Bytes PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (s : BitVec 256) : OpsNoTbl (spkLeakSessionOps P ℓ Dh encPt encT decT s) :=
  OpsNoTbl.sum (smOps_noTbl _ _ _ _ _ _ _ _ _) (spkLeakOps_noTbl P ℓ Dh encPt encT decT s)

theorem e2eUnifSamplers_ioPoly (Pt : Type) (ℓ : ℕ) (PQC : Type) [SampleableType PQC]
    (s : (Samplers.empty.sum (unifSamplers (S := spkLeakSessionSig Pt ℓ PQC) e2eUnifSort
      (fun _ => 1))).Samp) :
    let X := Samplers.empty.sum (unifSamplers (S := spkLeakSessionSig Pt ℓ PQC) e2eUnifSort
      (fun _ => 1))
    (X.sDom s).ioDeg unitIoDeg ≤ 4 ∧ (X.sTy s).ioDeg unitIoDeg ≤ 4 ∧
      (X.sDom s).ioCoef unitIoCoef + (X.sTy s).ioCoef unitIoCoef ≤ 682 * (X.sCost s + 2) := by
  rcases s with s | s
  · exact s.elim
  · rcases s with _ | _ | b <;> try cases b
    all_goals simp [Samplers.sum, Ty.ioCoef, Ty.ioDeg, unitIoCoef, unitIoDeg] <;> omega

theorem e2ePrfIface_ioPoly (Pt : Type) (ℓ : ℕ) (PQC : Type) [SampleableType PQC] :
    IfaceIoPoly (e2ePrfIface Pt ℓ PQC) unitIoCoef unitIoDeg 682 := by
  refine ⟨fun _ => ?_, e2eUnifSamplers_ioPoly Pt ℓ PQC⟩
  simp [e2ePrfIface, prfIface, Iface.withSamp, Ty.ioCoef, Ty.ioDeg, unitIoCoef, unitIoDeg]

theorem e2ePrgIface_ioPoly (Pt : Type) (ℓ : ℕ) (PQC : Type) [SampleableType PQC] :
    IfaceIoPoly (e2ePrgIface Pt ℓ PQC) unitIoCoef unitIoDeg 682 :=
  ⟨fun g => g.elim, e2eUnifSamplers_ioPoly Pt ℓ PQC⟩

theorem e2eCodec_ioPoly (Pt : Type) (ℓ : ℕ) (PQC : Type) :
    CodecIoPoly (e2eCodec Pt ℓ PQC) unitIoCoef unitIoDeg 682 :=
  smCodec_ioPoly _ _ _ _ _ _ _ _

/-- Honest-time table hypothesis for `spkLeakRedProg` and `hop2PrfRedKProg`. -/
theorem spkLeakPrf_ioHonest [SampleableType PQC] (P : Params Bytes PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (s : BitVec 256) :
    IoHonest (spkLeakSessionOps P ℓ Dh encPt encT decT s) (e2ePrfIface Pt ℓ PQC)
      (e2eCodec Pt ℓ PQC) :=
  IoHonest.of_poly (smSig_ioPoly _ _ _ _ _ _ _) (spkLeakSessionOps_ioPoly P ℓ Dh encPt encT decT s)
    (e2ePrfIface_ioPoly Pt ℓ PQC) (e2eCodec_ioPoly Pt ℓ PQC)

/-- Honest-time table hypothesis for `hop2PrgRedKProg`. -/
theorem spkLeakPrg_ioHonest [SampleableType PQC] (P : Params Bytes PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (s : BitVec 256) :
    IoHonest (spkLeakSessionOps P ℓ Dh encPt encT decT s) (e2ePrgIface Pt ℓ PQC)
      (e2eCodec Pt ℓ PQC) :=
  IoHonest.of_poly (smSig_ioPoly _ _ _ _ _ _ _) (spkLeakSessionOps_ioPoly P ℓ Dh encPt encT decT s)
    (e2ePrgIface_ioPoly Pt ℓ PQC) (e2eCodec_ioPoly Pt ℓ PQC)

end SpkLeak

/-! ## Standalone PRF tables (`spkLeakRedUProg`) -/

theorem prfSig_ioCapSound (Input Tag : Type) : SigIoCapSound (prfSig Input Tag) := by
  intro b x W h
  change 1 ≤ W at h
  change 1 + 1 ≤ W + 1
  omega

theorem prfSig_ioPoly (Input Tag : Type) :
    SigIoPoly (prfSig Input Tag) unitIoCoef unitIoDeg := by
  intro b W
  change W + 1 ≤ 1 * (W + 1) ^ 1
  simp

theorem prfConstantInputOps_noTbl {S : Sig} {b : S.Base} {C : Type}
    (c : C → (Ty.base b : Ty S).denote) : OpsNoTbl (prfConstantInputOps (.base b) c) :=
  fun _ => ⟨rfl, rfl⟩

theorem spkLeakRedU_ioHonest (Pt : Type) :
    IoHonest (prfConstantInputOps (S := prfSig Pt (BitVec 256)) (.base .inp) Empty.elim)
      ((prfIface (S := prfSig Pt (BitVec 256)) (.base .inp) (.base .tag)).withSamp
        (unifSamplers (S := prfSig Pt (BitVec 256)) (fun _ : Unit => PrfSort.tag) (fun _ => 1)))
      (prfCodec (S := prfSig Pt (BitVec 256)) (.base .inp) (.base .tag)) := by
  refine IoHonest.of_poly (prfSig_ioPoly _ _) (fun _ => ?_) ⟨fun _ => ?_, fun s => ?_⟩ ?_
  · simp [Ty.ioCoef, Ty.ioDeg, unitIoCoef, unitIoDeg]
  · simp [prfIface, Iface.withSamp, Ty.ioCoef, Ty.ioDeg, unitIoCoef, unitIoDeg]
  · rcases s with s | s
    · exact s.elim
    · rcases s with _ | _ | b
      all_goals
        simp [Iface.withSamp, Samplers.sum, Ty.ioCoef, Ty.ioDeg, unitIoCoef, unitIoDeg] <;> omega
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [prfCodec, Ty.ioCoef, Ty.ioDeg, unitIoCoef, unitIoDeg]

end ReductionDsl
