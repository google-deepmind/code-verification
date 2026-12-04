/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: discharging the codec conjuncts of the headline wires

Untrusted. `RAMTransducerBounded` / `RAMTwoStageBounded` (`OracleWordRAM.lean`) open with
codec conjuncts (`LawfulBitCodec` domain, `CanonBitCodec` query-answer sigma) on the challenger interface `W_chal`. This file splits those off:
`RAMTransducerBoundedRest` / `RAMTwoStageBoundedRest` are verbatim copies of the remaining
conjuncts, and for each of the seven PQXDH headline wires of `HeadlineRAM.lean` (`sigWire`,
`gdhWire`, `ckWire`, `mkWire`, `intWire`, `shcrWire`, `cpaWire`) the `*_bounded_iff` lemma states
that the trusted predicate is equivalent to its rest, the codec conjuncts being discharged by
`Form1/NativeCodecsLawful.lean` at exactly the instances the headline elaborates.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primPrfHmac_domain lawful_primPrfHmac_sigma lawful_primPrfMsgKeys_domain lawful_primPrfMsgKeys_sigma lawful_primSigDdh_domain lawful_primSigDdh_sigma lawful_prim_domain lawful_prim_sigma)
open MainSecurity (BitCodec CanonBitCodec GameWireCodec LawfulBitCodec OracleRAMTransducer RAMBudget RAMHandleChainHaltsWithin RAMMacros RAMStage1ChainHaltsWithin RAMTransducerBounded RAMTwoStageBounded TransducerWireSpec TwoStageRAMBudget TwoStageRAMTransducer TwoStageWireSpec)
open SignalPqxdh.Security.RAM (ckWire cpaWire gdhWire intWire mkWire shcrWire sigWire)

namespace Computational.Proofs.WordRAM.Form1.NativeCodecsLawfulWires

open OracleComp OracleSpec

/-- The conjuncts of `RAMTransducerBounded` after its two codec conjuncts. -/
@[expose] def RAMTransducerBoundedRest {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (M : RAMMacros)
    (qFuel : Nat) (B : RAMBudget) : Prop :=
  R.descBits ≤ B.desc ∧
  R.tStep ≤ B.steps ∧
  R.tInit + qFuel * R.tStep + R.tFin ≤ B.steps ∧
  RAMHandleChainHaltsWithin w R B.w M qFuel B.n_in B.space

theorem ramTransducerBounded_iff {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (hD : LawfulBitCodec W_chal.Domain) (hS : CanonBitCodec (Σ q : W_chal.Domain, W_chal.Range q))
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (M : RAMMacros)
    (qFuel : Nat) (B : RAMBudget) :
    RAMTransducerBounded w R M qFuel B ↔
      RAMTransducerBoundedRest w R M qFuel B :=
  ⟨fun h => h.2.2, fun h => ⟨hD, hS, h⟩⟩

/-- The conjuncts of `RAMTwoStageBounded` after its four codec conjuncts. -/
@[expose] def RAMTwoStageBoundedRest {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (M : RAMMacros)
    (qFuel₁ qFuel₂ : Nat) (B : TwoStageRAMBudget) : Prop :=
  R.descBits ≤ B.desc ∧
  R.tPre ≤ B.steps₁ ∧
  R.tInit + qFuel₁ * R.tPre + R.tCD ≤ B.steps₁ ∧
  R.tPost ≤ B.steps₂ ∧
  R.tRes + qFuel₂ * R.tPost + R.tFin ≤ B.steps₂ ∧
  RAMStage1ChainHaltsWithin w R B.w M qFuel₁ qFuel₂ B.n_in B.space

theorem ramTwoStageBounded_iff {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (hD₁ : LawfulBitCodec W_chal₁.Domain)
    (hS₁ : CanonBitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q))
    (hD₂ : LawfulBitCodec W_chal₂.Domain)
    (hS₂ : CanonBitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q))
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (M : RAMMacros)
    (qFuel₁ qFuel₂ : Nat) (B : TwoStageRAMBudget) :
    RAMTwoStageBounded w R M qFuel₁ qFuel₂ B ↔
      RAMTwoStageBoundedRest w R M qFuel₁ qFuel₂ B :=
  ⟨fun h => h.2.2.2.2, fun h => ⟨hD₁, hS₁, hD₂, hS₂, h⟩⟩

/-! ## The seven headline wires -/

section Wires

variable {ι : Type} {G : OracleSpec ι} (g : GameWireCodec G)

theorem sigWire_bounded_iff (R : OracleRAMTransducer) (M : RAMMacros)
    (qFuel : Nat) (B : RAMBudget) :
    RAMTransducerBounded (sigWire g) R M qFuel B ↔
      RAMTransducerBoundedRest (sigWire g) R M qFuel B :=
  ramTransducerBounded_iff lawful_primSigDdh_domain (lawful_primSigDdh_sigma).canon _ _ _ _ _

theorem gdhWire_bounded_iff (R : OracleRAMTransducer) (M : RAMMacros)
    (qFuel : Nat) (B : RAMBudget) :
    RAMTransducerBounded (gdhWire g) R M qFuel B ↔
      RAMTransducerBoundedRest (gdhWire g) R M qFuel B :=
  ramTransducerBounded_iff lawful_primSigDdh_domain (lawful_primSigDdh_sigma).canon _ _ _ _ _

theorem ckWire_bounded_iff (R : OracleRAMTransducer) (M : RAMMacros)
    (qFuel : Nat) (B : RAMBudget) :
    RAMTransducerBounded (ckWire g) R M qFuel B ↔
      RAMTransducerBoundedRest (ckWire g) R M qFuel B :=
  ramTransducerBounded_iff lawful_prim_domain (lawful_prim_sigma).canon _ _ _ _ _

theorem mkWire_bounded_iff (R : OracleRAMTransducer) (M : RAMMacros)
    (qFuel : Nat) (B : RAMBudget) :
    RAMTransducerBounded (mkWire g) R M qFuel B ↔
      RAMTransducerBoundedRest (mkWire g) R M qFuel B :=
  ramTransducerBounded_iff lawful_primPrfMsgKeys_domain (lawful_primPrfMsgKeys_sigma).canon
    _ _ _ _ _

theorem intWire_bounded_iff (R : OracleRAMTransducer) (M : RAMMacros)
    (qFuel : Nat) (B : RAMBudget) :
    RAMTransducerBounded (intWire g) R M qFuel B ↔
      RAMTransducerBoundedRest (intWire g) R M qFuel B :=
  ramTransducerBounded_iff lawful_primPrfHmac_domain (lawful_primPrfHmac_sigma).canon _ _ _ _ _

theorem shcrWire_bounded_iff (R : TwoStageRAMTransducer) (M : RAMMacros)
    (qFuel₁ qFuel₂ : Nat) (B : TwoStageRAMBudget) :
    RAMTwoStageBounded (shcrWire g) R M qFuel₁ qFuel₂ B ↔
      RAMTwoStageBoundedRest (shcrWire g) R M qFuel₁ qFuel₂ B :=
  ramTwoStageBounded_iff lawful_prim_domain (lawful_prim_sigma).canon lawful_prim_domain
    (lawful_prim_sigma).canon _ _ _ _ _ _

theorem cpaWire_bounded_iff (R : TwoStageRAMTransducer) (M : RAMMacros)
    (qFuel₁ qFuel₂ : Nat) (B : TwoStageRAMBudget) :
    RAMTwoStageBounded (cpaWire g) R M qFuel₁ qFuel₂ B ↔
      RAMTwoStageBoundedRest (cpaWire g) R M qFuel₁ qFuel₂ B :=
  ramTwoStageBounded_iff lawful_prim_domain (lawful_prim_sigma).canon lawful_prim_domain
    (lawful_prim_sigma).canon _ _ _ _ _ _

end Wires

end Computational.Proofs.WordRAM.Form1.NativeCodecsLawfulWires
