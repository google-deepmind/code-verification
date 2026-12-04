/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.E2E.Dsl.M4AtomicWitness  -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.GenericGameModel

/-!
# Word-RAM multi-session composition (L3, form 1): assembly from a DSL link

Untrusted. Reduces `ModelSecureRAM S ℓ` (option C: primitives as oracles) (`Specifications/Composition/HeadlineRAM.lean`) to a
per-instance **link** (`ModelRAMLink`) between the word-RAM bundle `R : ModelRAMReds` and the
proved `ReductionDsl` witness `concreteCompositionRedsAtomicV2` (`modelSecure_atomic`):

* `kindQB` / `prefixMQ`: the query-count conjuncts of the headline, stated on the word-RAM evals.
  Under the capQ redesign (D-2) these become `isQueryBoundP_capQ` instances.
* `kindAdv`: the `KeyInd` advantage of `kindRed ∘ B_A` equals that of the DSL `kindRed ∘ B_A`.
  `keyIndAdv_eq_of_run_eq` derives it from the `stateful` field of `SimAgreesQ` at the `KeyInd`
  challenger.
* `prefixBias`: for each session `k` and bit `flip`, the stage-1-mixed `SM.gameR` distribution of
  `prefixRed k` equals the DSL one. `prefixDist_eq_of_bind_eq` derives it from the `stateful`
  field of `SimAgrees2QY` (stage 1 under `stageOneAsProbComp`, stage 2 under `SM.gameR`).

`modelSecureRAM_of_link` then transfers the DSL bound `concreteCompositionRedsAtomic_spec` along
the link, with `ComposedAdvantage = bias bhE2EExpWithKi` (`composedExp_modelIface`). Nothing here
depends on how `R` is built, so the file ports to the option-C wires by restating the four link
fields at the new eval shape.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec)
open MainSecurity.RAMBound (AllGameQueriesFit RAMWidthOK RAMWordWindow ramWireMax)

namespace Computational.Proofs.WordRAM.Form1.Composition.Assembly

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open CryptoGames.LibsignalSession (Crypto PublicKey GhostState)
open CryptoGames.SM (MakesAtMostQueries gameR)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes bhTargetGameSpec CompositionCostedReductions
  stageOneAsProbComp keyIndReductionBudget KeyIndAdvantageForHandshake
  pqxdhKeyIndExpForHandshake bhE2EExpWithKi paramsIdsWithSpqr sessionSchemeFixedSpk
  configRefuseEarlyBobCorr composedSpec modelIface modelAdvRun ComposedAdvantage
  ModelAdversaryPerInstanceBounded bhE2ECostBudget)
open CryptoVerification.E2E.RAM (ModelRAMReds ModelRAMFamily ModelRAMRedsOK ModelPrimArgs
  kindAdv prefixStage1 prefixStage2 modelRAMTime modelRAMTimeByKind modelWireMin kindWire
  prefixWire ModelSecureRAM)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded
  bhTargetAdvPerInstanceBounded_modelAdvRun)
open Computational.Proofs.E2E.Dsl.M4AtomicWitness (concreteCompositionRedsAtomicV2
  concreteCompositionRedsAtomic_spec)

/-! ## 1. The link -/

/-- Link between the word-RAM bundle `R` (macro table `M`, word size `w`) and a DSL composition
bundle `Re` on the adversary `B_A`, at budget `(b, qStart, qs)` and query fuel `qTot`: the
headline's two query-count conjuncts on the word-RAM evals, equality of the `KeyInd` advantages
of `kindRed ∘ B_A`, and equality of every stage-1-mixed single-session `SM.gameR` distribution of
`prefixRed k`. -/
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

/-! ## 2. Link fields from simulation equalities -/

/-- The `KeyInd` advantage depends on the adversary only through its run under the `KeyInd`
challenger (`unifSpec` lifted, plus `ki`) from every initial state. This is the shape of the
`stateful` field of `SimAgreesQ` at that challenger. -/
theorem keyIndAdv_eq_of_run_eq (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (A A' : SignalPqxdh.KeyIndAdversary S)
    (h : ∀ s₀ : SignalPqxdh.KeyIndState S,
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (SignalPqxdh.KeyIndState S) ProbComp) + ki) A.run).run s₀ =
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (SignalPqxdh.KeyIndState S) ProbComp) + ki) A'.run).run s₀) :
    KeyIndAdvantageForHandshake S P ki A = KeyIndAdvantageForHandshake S P ki A' := by
  unfold KeyIndAdvantageForHandshake pqxdhKeyIndExpForHandshake
  simp only [h]

/-- Distributional equality of a stage-1-then-stage-2 experiment from equality of the
computations, as given by the `stateful` field of `SimAgrees2QY` with
`chal₁ = stageOneAsProbComp`'s handler. -/
theorem prefixDist_eq_of_bind_eq {α β : Type} (X : ProbComp α) (Y : ProbComp β)
    (f : α → ProbComp Bool) (g : β → ProbComp Bool) (h : (X >>= f) = (Y >>= g)) :
    𝒟[X >>= f] = 𝒟[Y >>= g] := by
  rw [h]

/-! ## 3. Assembly -/

/-- The DSL-side bias bound of a composition bundle `Re` on `B_A` (third conjunct of
`concreteCompositionRedsAtomic_spec`): under `WellFormedPrimitivesδ P`, the target-game bias of
`B_A` is at most twice the `KeyInd` advantage of `Re.kindRed ∘ B_A` plus the per-session
worst-`flip` stage-1-mixed `SM.gameR` biases of `Re.prefixRed k`. -/
def DslBiasBound {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qStart qTot : ℕ)
    (Re : CompositionCostedReductions S ℓ P C K qep decT encT)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : Prop :=
  SignalPqxdh.WellFormedPrimitivesδ P →
    𝒟[bhE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
        B_A].boolBias ≤
      2 * KeyIndAdvantageForHandshake S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P)
          ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ +
        ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
            fun o =>
              gameR
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
                3 qep (configRefuseEarlyBobCorr decT encT)
                ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias

/-- The proved DSL witness `concreteCompositionRedsAtomicV2` satisfies `DslBiasBound` on every
per-instance-bounded `B_A`. -/
theorem dslBiasBound_atomic {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
    DslBiasBound S ℓ P C K qep decT encT qStart
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (concreteCompositionRedsAtomicV2 (Pt := Pt) S ℓ P C K qep decT encT b qStart
        (∑ k ∈ Finset.range qStart, qs k) (Finset.sup (Finset.range qStart) qs))
      B_A :=
  (concreteCompositionRedsAtomic_spec (Pt := Pt) S ℓ P C K qep decT encT b qStart qs B_A hB).2.2

/-- A DSL composition family, per instance (`CompositionCostedReductionFamily`). -/
abbrev DslFamily (Pt : Type) (S : SignalPqxdh.Setup) (ℓ : ℕ) : Type :=
  ∀ (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey),
    CryptoVerification.E2E.CompositionCostedReductionFamily S ℓ P C K qep decT encT

/-- The DSL family `Re` satisfies `DslBiasBound` on every per-instance-bounded `B_A`. -/
def DslFamilyBiasBound {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ) (Re : DslFamily Pt S ℓ) :
    Prop :=
  ∀ (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool),
    BhTargetAdvPerInstanceBounded S B_A b qStart qs →
    DslBiasBound S ℓ P C K qep decT encT qStart
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (Re P C K qep decT encT b qStart (∑ k ∈ Finset.range qStart, qs k)
        (Finset.sup (Finset.range qStart) qs))
      B_A

/-- **The word-RAM obligation** for a DSL family `Re`: at every instance there is a word-RAM family
`D` meeting `ModelRAMRedsOK` and linked (`ModelRAMLink`) to `Re` on every per-instance-bounded
`B_A` whose game queries fit in `n` bits. -/
def ModelRAMLinked {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) (Re : DslFamily Pt S ℓ) : Prop :=
  ∀ (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (lam : Pt)
    (w n : ℕ), RAMWordWindow w → modelWireMin ≤ n → n ≤ ramWireMax →
    SignalPqxdh.SetupFits32 S →
    ∃ D : ModelRAMFamily,
      (∀ (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        RAMWidthOK w
            (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n))
            n →
          ModelRAMRedsOK S ℓ Pt qep w n b qStart qs
            (D b qStart (∑ k ∈ Finset.range qStart, qs k)
              (Finset.sup (Finset.range qStart) qs))) ∧
      ∀ (_hP : SignalPqxdh.WellFormedPrimitivesδ P)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hW : RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n))
          n)
        (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
        (_hB : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
        (_hfit : AllGameQueriesFit n B_A),
        ModelRAMLink S ℓ P C K qep decT encT
          (⟨P, ⟨C, K, Dh, encPt, encT, decT, lam⟩⟩ : ModelPrimArgs ℓ Pt) w b qStart qs
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
          (bhE2ECostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k)
            (Finset.sup (Finset.range qStart) qs) qep ℓ)
          (D b qStart (∑ k ∈ Finset.range qStart, qs k) (Finset.sup (Finset.range qStart) qs))
          (Re P C K qep decT encT b qStart (∑ k ∈ Finset.range qStart, qs k)
            (Finset.sup (Finset.range qStart) qs))
          B_A

/-- **`ModelSecureRAM` from a link to any DSL family with the DSL bias bound** (generic in the
bundle `Re`; instantiated at `concreteCompositionRedsAtomicV2` by `modelSecureRAM_of_link`). -/
theorem modelSecureRAM_of_link_gen {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) (Re : DslFamily Pt S ℓ)
    (hDsl : DslFamilyBiasBound S ℓ Re) (hLink : ModelRAMLinked S ℓ Re) :
    ModelSecureRAM (Pt := Pt) S ℓ := by
  intro _hPt P C K qep decT encT Dh encPt lam w n hw hn₁ hn₂ hS
  obtain ⟨D, hOK, hL⟩ := hLink P C K qep decT encT Dh encPt lam w n hw hn₁ hn₂ hS
  refine ⟨D, hOK, fun hP b qStart qs hW A hA hfit => ?_⟩
  have hB := bhTargetAdvPerInstanceBounded_modelAdvRun hA
  have L := hL hP b qStart qs hW (modelAdvRun A) hB hfit
  have hT := hDsl P C K qep decT encT b qStart qs (modelAdvRun A) hB
  refine ⟨L.kindQB, L.prefixMQ, ?_⟩
  have hAdvEq :
      ComposedAdvantage
        (modelIface (ℓ := ℓ) P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT) A =
        𝒟[bhE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
          (modelAdvRun A)].boolBias := by
    unfold ComposedAdvantage
    rw [CryptoVerification.E2E.composedExp_modelIface]
  rw [hAdvEq, L.kindAdv]
  refine (hT hP).trans (le_of_eq ?_)
  refine congrArg (HAdd.hAdd _) ?_
  refine Finset.sum_congr rfl fun k hk => iSup_congr fun flip => ?_
  rw [L.prefixBias k (Finset.mem_range.mp hk) flip]

/-- The proved DSL witness `concreteCompositionRedsAtomicV2` as a `DslFamily`. -/
abbrev atomicFamily (Pt : Type) (S : SignalPqxdh.Setup) (ℓ : ℕ) : DslFamily Pt S ℓ :=
  fun P C K qep decT encT b qStart qDR qInst =>
    concreteCompositionRedsAtomicV2 (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst

theorem dslFamilyBiasBound_atomic (Pt : Type) (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    DslFamilyBiasBound S ℓ (atomicFamily Pt S ℓ) :=
  fun P C K qep decT encT b qStart qs B_A hB =>
    dslBiasBound_atomic S ℓ P C K qep decT encT b qStart qs B_A hB

/-- **`ModelSecureRAM` from a link to the proved DSL witness** `concreteCompositionRedsAtomicV2`.
The single remaining obligation is `ModelRAMLinked S ℓ (atomicFamily Pt S ℓ)`. -/
theorem modelSecureRAM_of_link {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (hLink : ModelRAMLinked S ℓ (atomicFamily Pt S ℓ)) :
    ModelSecureRAM (Pt := Pt) S ℓ :=
  modelSecureRAM_of_link_gen S ℓ (atomicFamily Pt S ℓ) (dslFamilyBiasBound_atomic Pt S ℓ) hLink

end Computational.Proofs.WordRAM.Form1.Composition.Assembly
