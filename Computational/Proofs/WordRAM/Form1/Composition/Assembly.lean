/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.E2E.Dsl.M4AtomicWitness  -- proof-setup: allow-public-import

/-!
# Word-RAM multi-session composition (L3, form 1): DSL link interface

Untrusted. Defines `ModelRAMLink` (linking a word-RAM bundle `R : ModelRAMReds` to a DSL
composition bundle `Re`), `DslFamily`, and `atomicFamily`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec)

namespace Computational.Proofs.WordRAM.Form1.Composition.Assembly

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (MakesAtMostQueries gameR)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (bhTargetGameSpec CompositionCostedReductions stageOneAsProbComp
  keyIndReductionBudget KeyIndAdvantageForHandshake paramsIdsWithSpqr sessionSchemeFixedSpk
  configRefuseEarlyBobCorr)
open CryptoVerification.E2E.RAM (ModelRAMReds ModelPrimArgs kindAdv prefixStage1 prefixStage2
  kindWire)
open Computational.Proofs.E2E.Dsl.M4AtomicWitness (concreteCompositionRedsAtomicV2)

/-- Link between the word-RAM bundle `R` (word size `w`) and a DSL composition bundle `Re` on the
adversary `B_A`, at budget `(b, qStart, qs)` and query fuel `qTot`: the headline's two query-count
conjuncts on the word-RAM evals, equality of the `KeyInd` advantages of `kindRed ∘ B_A`, and
equality of every stage-1-mixed single-session `SM.gameR` distribution of `prefixRed k`. -/
structure ModelRAMLink {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (qTot c : ℕ)
    (R : ModelRAMReds) (Re : CompositionCostedReductions S ℓ P C K qep decT encT)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : Prop where
  /-- `kindRed ∘ B_A` (word-RAM) is within `keyIndReductionBudget`. -/
  kindQB : SignalPqxdh.QueryBounded
    (kindAdv MP w qTot c (kindWire S ℓ Pt) R.kindRed B_A)
    (keyIndReductionBudget S qStart b)
  /-- Every stage-2 word-RAM adversary makes at most `qs k` `SM` queries. -/
  prefixMQ : ∀ k < qStart,
    ∀ o ∈ support (stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) B_A)),
    ∀ flip, MakesAtMostQueries (prefixStage2 MP w qTot c (R.prefixRed k) o.2 flip) (qs k)
  /-- Equal `KeyInd` advantages (one-key real handshake) of the word-RAM and DSL `kindRed ∘ B_A`. -/
  kindAdv :
    KeyIndAdvantageForHandshake S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P)
        (kindAdv MP w qTot c (kindWire S ℓ Pt) R.kindRed B_A) =
      KeyIndAdvantageForHandshake S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P)
        ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
  /-- Equal stage-1-mixed `SM.gameR` distributions of `prefixRed k` at every `flip`. -/
  prefixBias : ∀ k < qStart, ∀ flip : Bool,
    𝒟[stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) B_A) >>=
      fun o =>
        gameR
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
          3 qep (configRefuseEarlyBobCorr decT encT)
          (prefixStage2 MP w qTot c (R.prefixRed k) o.2 flip)] =
      𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
        fun o =>
          gameR
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
            3 qep (configRefuseEarlyBobCorr decT encT)
            ((Re.prefixRed k).eval2 o.2 flip qTot false)]

/-- A DSL composition family, per instance (`CompositionCostedReductionFamily`). -/
abbrev DslFamily (Pt : Type) (S : SignalPqxdh.Setup) (ℓ : ℕ) : Type :=
  ∀ (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey),
    CryptoVerification.E2E.CompositionCostedReductionFamily S ℓ P C K qep decT encT

/-- The proved DSL witness `concreteCompositionRedsAtomicV2` as a `DslFamily`. -/
abbrev atomicFamily (Pt : Type) (S : SignalPqxdh.Setup) (ℓ : ℕ) : DslFamily Pt S ℓ :=
  fun P C K qep decT encT b qStart qDR qInst =>
    concreteCompositionRedsAtomicV2 (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst

end Computational.Proofs.WordRAM.Form1.Composition.Assembly
