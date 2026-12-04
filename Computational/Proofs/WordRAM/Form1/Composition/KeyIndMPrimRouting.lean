/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Semantic Oracle Routing & Game-Advantage Bridges for `KeyIndMPrimTransducerLinksSlack`

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides the reusable `OracleComp` routing, `IsQueryBoundP` transfer, `MPrimAnsHonest` /
`MPrimSigDdhHonest` honest-oracle factorization, lifted 1-stage (`mprimEval1`) and 2-stage
(`mprimStage1`, `mprimStage2`) kernels, and end-to-end game-advantage lemmas
(`gapSig_adv_le_of_mprimEval1`, `gapDh_adv_le_of_mprimEval1`, `kemShCr_adv_le_of_mprimStage12`)
for closing all three arms of `KeyIndMPrimTransducerLinksSlack` (`Composition/AbstractBridge.lean`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec GameWireCodec OracleRAMTransducer
  RAMMacros RAMProgram RAMSnapshot RAMTransducerMid ShortAnsAt TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec WireCodec ansBudgetSum capQ₀ eqOnAnsAt evalRAMPhase
  restrictAnsAt routeUnifAssoc specAnsAt stepFuel)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ GapDhWithSign
  GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KemShCr KemShCrAdv KeyIndAdversary KeyIndQuery
  PrimBaseSpec PrimQuery Primitives QueryBudget Setup SigQuery gapDhOracleSpec gapDhWithSignExp
  gapSigEufCmaExp isDdhChalQuery isPrimQuery isPrimQuery₀ isSigChalQuery kemShCrExp keyIndSpec
  kyberCtLen kyberPkLen primBaseImpl primImpl primSpec sampleCoins32 sampleKemKeyGen
  sampleRandom64 sigAndDdhSpec sigOracleSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (gdhAdvOf gdhWire keyIndGame shcrAdvOf shcrWire sigAdvOf
  sigWire)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded primAnsBudget ramWireMin
  sigAndDdhAnsBudget)
open _root_.SessionPrim (sessPrimImpl sessPrimSpec)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessPrimBundle mprimAnsBudget
  routeMPrimToPrimBase routeMPrimToSigDdh sessPrimAnsBudget simMPrimAdv simMPrimCoin)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (answersFitAt_sum encode_bool_len
  encode_bytes_len encode_prod_len mprim_shortAnsAt primImpl_shortAnsAt sessPrimImpl_shortAnsAt
  shortAnsAt_singleOracleSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff sigSign_byte_len
  sigAndDdh_stateless_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded GdhInHonest
  KeyIndAdvOK PrimAnsHonest RAMHandleChainHonestResp RAMHandleLoopHonestResp RAMRed2ForAbstract
  RAMRedForAbstract RAMStage1ChainHonestResp RAMStage1LoopHonestResp RAMStage2PausedHonestResp
  RAMStage2PostLoopHonestResp ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest SigInHonest gdhChalPreds
  isGameKind isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded keyIndNIO liftChalPred
  pqChalAnsBudget pqPrimAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure eqOnAnsAt_pure_left
  eqOnAnsAt_queryBind_inl_left eqOnAnsAt_queryBind_inr_left)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (isQueryBoundP_of_bind_left
  isQueryBoundP_of_bind_right_mem_support kemShCr_eq_of_primBaseImpl_coup
  pqPrimAnsBudget_eq_primAnsBudget simulateQ_capQ_eq_of_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (assocDom capQ_simulateQ_routeUnifAssoc
  pqChalAnsBudget_eq_sigAndDdh primBaseImpl_liftTarget_inl_run primBaseImpl_liftTarget_inr_mem
  shortAnsNonemptyAt_sigAndDdh shortAnsNonemptyAt_sum sigPkGen_honest_and_fit
  simulateQ_routeUnifAssoc_split simulateQ_stateful_capQ_eq_of_restrictAnsAt
  simulateQ_stateful_eq_of_honest simulateQ_unifBridge_toQueryImpl unifAssocBridge_toQueryImpl
  x25519Base_pair_honest_and_fit)

/-! ## §1. `ShortAnsNonemptyAt`, Honest `MPrim` Predicates, and `restrictAnsToHonest` -/

private theorem probComp_support_nonempty {α : Type} (m : ProbComp α) : ∃ a, a ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind _ _ ih => obtain ⟨a, ha⟩ := ih 0; exact ⟨a, (mem_support_bind_iff _ _ _).2 ⟨0, by simp, ha⟩⟩

/-- Nonempty `ShortAnsAt` witness on `MPrimGA ℓ Pt` under `mprimAnsBudget ℓ`. -/
theorem mprim_shortAns_nonempty (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) := fun mpq => by
  obtain ⟨a, ha⟩ := probComp_support_nonempty
    ((primImpl MP.P + sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) mpq)
  exact ⟨a, mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr mpq a ha⟩

/-- Nonempty `ShortAnsAt` witness on `MPrimGA ℓ Pt + sigAndDdhSpec`. -/
theorem mprimSigDdh_shortAns_nonempty (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt + sigAndDdhSpec)
      (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) :=
  shortAnsNonemptyAt_sum (mprim_shortAns_nonempty ℓ Pt hPt MP hP hSpqr) shortAnsNonemptyAt_sigAndDdh

/-- Honest `MPrimGA ℓ Pt` answer predicate at `MP`: realizable by `MP` and within `mprimAnsBudget ℓ`. -/
@[expose] def MPrimAnsHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) :
    (q : (MPrimGA ℓ Pt).Domain) → (MPrimGA ℓ Pt).Range q → Prop
  | .inl pq, a => a ∈ support (primImpl MP.P pq) ∧ ShortAnsAt primSpec primAnsBudget pq a
  | .inr spq, a =>
      a ∈ support (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq) ∧
      ShortAnsAt (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) spq a

/-- Honest `MPrimGA ℓ Pt + sigAndDdhSpec` answer predicate at `MP`. -/
@[expose] def MPrimSigDdhHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) :
    (q : (MPrimGA ℓ Pt + sigAndDdhSpec).Domain) → (MPrimGA ℓ Pt + sigAndDdhSpec).Range q → Prop
  | .inl mpq, a => MPrimAnsHonest ℓ Pt MP mpq a
  | .inr cq, a => SigDdhAnsHonest (.inr cq) a ∧ ShortAnsAt sigAndDdhSpec sigAndDdhAnsBudget cq a

theorem mprimAnsHonest_shortAnsAt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt}
    (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q)
    (h : MPrimAnsHonest ℓ Pt MP q a) : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) q a := by
  rcases q with pq | spq
  · exact (shortAnsAt_sum_inl_iff primSpec (sessPrimSpec ℓ Pt) _ _ pq a).2 h.2
  · exact (shortAnsAt_sum_inr_iff primSpec (sessPrimSpec ℓ Pt) _ _ spq a).2 h.2

theorem mprimSigDdhHonest_shortAnsAt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt}
    (q : (MPrimGA ℓ Pt + sigAndDdhSpec).Domain) (a : (MPrimGA ℓ Pt + sigAndDdhSpec).Range q)
    (h : MPrimSigDdhHonest ℓ Pt MP q a) :
    ShortAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) q a := by
  rcases q with mpq | cq
  · exact (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) sigAndDdhSpec _ _ mpq a).2 (mprimAnsHonest_shortAnsAt mpq a h)
  · exact (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) sigAndDdhSpec _ _ cq a).2 h.2

/-- Combined `MPrimGA ℓ Pt` implementation in `ProbComp`. -/
@[expose] def mprimProbImpl (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) : QueryImpl (MPrimGA ℓ Pt) ProbComp :=
  primImpl MP.P + sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam

theorem mprimAnsHonest_of_mprimProbImpl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q)
    (ha : a ∈ support (mprimProbImpl ℓ Pt MP q)) : MPrimAnsHonest ℓ Pt MP q a := by
  rcases q with pq | spq
  · exact ⟨ha, primImpl_shortAnsAt hP hSpqr pq a ha⟩
  · exact ⟨ha, sessPrimImpl_shortAnsAt ℓ Pt hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq a ha⟩

theorem mprimAnsHonest_of_simMPrimCoin {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q)
    (ha : a ∈ support (simMPrimCoin ℓ Pt MP (.inr q))) : MPrimAnsHonest ℓ Pt MP q a :=
  mprimAnsHonest_of_mprimProbImpl hPt hP hSpqr q a (by rcases q with _ | _ <;> exact ha)

theorem mprimAnsHonest_primAnsHonest {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt}
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {pq : PrimQuery} {a : primSpec.Range pq} (h : MPrimAnsHonest ℓ Pt MP (.inl pq) a) :
    PrimAnsHonest pq a := ⟨MP.P, hP, hSpqr, h.1⟩

/-- Oracle morphism refining `specAnsAt W ansW` to `specHonest W honestW` when `honestW → ShortAnsAt`. -/
@[expose] def restrictAnsToHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansW q a) :
    QueryImpl (unifSpec + specAnsAt W ansW) (OracleComp (unifSpec + specHonest W honestW))
  | .inl u => (OracleSpec.query (spec := unifSpec + specHonest W honestW) (.inl u) :
        OracleComp (unifSpec + specHonest W honestW) (unifSpec.Range u))
  | .inr q =>
      (fun s : { a : W.Range q // honestW q a } =>
        (⟨s.1, hImp q s.1 s.2⟩ : { a : W.Range q // ShortAnsAt W ansW q a })) <$>
        (OracleSpec.query (spec := unifSpec + specHonest W honestW) (.inr q) :
          OracleComp (unifSpec + specHonest W honestW) { a : W.Range q // honestW q a })

private theorem simulateQ_oq {ι : Type} {spec : OracleSpec ι}
    {M : Type → Type} [Monad M] [LawfulMonad M]
    (impl : QueryImpl spec M) (t : spec.Domain) :
    simulateQ impl (query (spec := spec) t) = impl t :=
  simulateQ_spec_query impl t

private theorem simulateQ_refine_subtype {ι : Type} {W spec₁ spec₂ : OracleSpec ι}
    (impl₂ : QueryImpl (unifSpec + W) (OracleComp (unifSpec + spec₂)))
    (impl₁ : QueryImpl (unifSpec + W) (OracleComp (unifSpec + spec₁)))
    (narrow : QueryImpl (unifSpec + spec₂) (OracleComp (unifSpec + spec₁)))
    (hStep : ∀ t, simulateQ narrow (impl₂ t) = impl₁ t)
    {α : Type} (Z : OracleComp (unifSpec + W) α) :
    simulateQ narrow (simulateQ impl₂ Z) = simulateQ impl₁ Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t mx ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, hStep t, simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun v => ih v

theorem simulateQ_restrictAnsToHonest_restrictAnsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansW q a)
    {α : Type} (Z : OracleComp (unifSpec + W) α) :
    simulateQ (restrictAnsToHonest hImp) (simulateQ (restrictAnsAt (spec := W) ansW) Z) =
      simulateQ (restrictHonest honestW) Z :=
  simulateQ_refine_subtype (restrictAnsAt (spec := W) ansW) (restrictHonest honestW) (restrictAnsToHonest hImp) (fun t => by
    rcases t with u | q
    · exact simulateQ_oq _ (Sum.inl u)
    · dsimp only [restrictAnsAt, restrictHonest]; rw [simulateQ_map, simulateQ_oq]
      dsimp only [restrictAnsToHonest]; rw [Functor.map_map] ) Z

theorem support_simulateQ_subset {ι₁ ι₂ : Type} {spec₁ : OracleSpec.{0, 0} ι₁}
    {spec₂ : OracleSpec.{0, 0} ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) {α : Type} :
    ∀ (J : OracleComp spec₁ α) {z : α}, z ∈ support (simulateQ impl J) → z ∈ support J := fun J => by
  induction J using OracleComp.inductionOn with
  | pure _ => intro _ hz; simpa using hz
  | query_bind _ _ ih =>
    intro _ hz; rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hz
    obtain ⟨u, _, hzu⟩ := hz; exact (mem_support_bind_iff _ _ _).2 ⟨u, by simp, ih u hzu⟩

theorem coupPure_simulateQ {ι₁ ι₂ : Type} {spec₁ : OracleSpec.{0, 0} ι₁}
    {spec₂ : OracleSpec.{0, 0} ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂))
    {α β : Type} {Rel : α → β → Prop} {x : OracleComp spec₁ α} {y : OracleComp spec₁ β}
    (h : CoupPure Rel x y) : CoupPure Rel (simulateQ impl x) (simulateQ impl y) := by
  obtain ⟨J, rfl, rfl, hJR⟩ := h
  exact ⟨simulateQ impl J, by rw [simulateQ_map], by rw [simulateQ_map], fun p hp => hJR p (support_simulateQ_subset impl J hp)⟩

theorem coupPure_restrictHonest_of_ansAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansW q a)
    {α β : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + W) α} {Y : OracleComp (unifSpec + W) β}
    (h : CoupPure Rel (simulateQ (restrictAnsAt (spec := W) ansW) X)
      (simulateQ (restrictAnsAt (spec := W) ansW) Y)) :
    CoupPure Rel (simulateQ (restrictHonest honestW) X) (simulateQ (restrictHonest honestW) Y) := by
  rw [← simulateQ_restrictAnsToHonest_restrictAnsAt hImp X, ← simulateQ_restrictAnsToHonest_restrictAnsAt hImp Y]
  exact coupPure_simulateQ (restrictAnsToHonest hImp) h

theorem eq_restrictHonest_of_ansAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansW q a)
    {α : Type} {X Y : OracleComp (unifSpec + W) α}
    (h : eqOnAnsAt (spec := W) ansW X Y) :
    simulateQ (restrictHonest honestW) X = simulateQ (restrictHonest honestW) Y := by
  rw [← simulateQ_restrictAnsToHonest_restrictAnsAt hImp X, ← simulateQ_restrictAnsToHonest_restrictAnsAt hImp Y, h]

theorem eqOnAnsAt_mono {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ans₁ ans₂ : W.Domain → ℕ} (hle : ∀ q, ans₁ q ≤ ans₂ q)
    {α : Type} {X Y : OracleComp (unifSpec + W) α}
    (h : eqOnAnsAt (spec := W) ans₂ X Y) : eqOnAnsAt (spec := W) ans₁ X Y := by
  let narrow : QueryImpl (unifSpec + specAnsAt W ans₂) (OracleComp (unifSpec + specAnsAt W ans₁))
    | .inl u => (OracleSpec.query (spec := unifSpec + specAnsAt W ans₁) (.inl u) :
        OracleComp (unifSpec + specAnsAt W ans₁) (unifSpec.Range u))
    | .inr q => (fun s : { a : W.Range q // ShortAnsAt W ans₁ q a } =>
        (⟨s.1, le_trans s.2 (Nat.add_le_add_left (hle q) _)⟩ : { a : W.Range q // ShortAnsAt W ans₂ q a })) <$>
        (OracleSpec.query (spec := unifSpec + specAnsAt W ans₁) (.inr q) :
          OracleComp (unifSpec + specAnsAt W ans₁) { a : W.Range q // ShortAnsAt W ans₁ q a })
  have hFac : ∀ Z : OracleComp (unifSpec + W) α,
      simulateQ narrow (simulateQ (restrictAnsAt (spec := W) ans₂) Z) = simulateQ (restrictAnsAt (spec := W) ans₁) Z :=
    simulateQ_refine_subtype (restrictAnsAt (spec := W) ans₂) (restrictAnsAt (spec := W) ans₁) narrow fun t => by
      rcases t with u | q
      · exact simulateQ_oq _ (Sum.inl u)
      · dsimp only [restrictAnsAt]; rw [simulateQ_map, simulateQ_oq]; dsimp only [narrow]; rw [Functor.map_map]; rfl
  unfold eqOnAnsAt at h ⊢; rw [← hFac X, ← hFac Y, h]

/-! ## §2. `IsQueryBoundP` & Simulation Across `routeMPrimToSigDdh` and `routeMPrimToPrimBase` -/

private theorem isQueryBoundP_simulateQ_imp {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂))
    (P₁ : ι₁ → Prop) [DecidablePred P₁] (P₂ : ι₂ → Bool)
    (h0 : ∀ q, ¬ P₁ q → IsQueryBoundP (impl q) (fun x => P₂ x = true) 0)
    (h1 : ∀ q, P₁ q → IsQueryBoundP (impl q) (fun x => P₂ x = true) 1)
    {α : Type} (X : OracleComp spec₁ α) {m : ℕ} (h : IsQueryBoundP X P₁ m) :
    IsQueryBoundP (simulateQ impl X) (fun x => P₂ x = true) m := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure a => rw [simulateQ_pure]; exact (isQueryBoundP_pure _ a 0).mono (Nat.zero_le m)
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h; rw [simulateQ_bind, simulateQ_spec_query]
    by_cases ht : P₁ t
    · have := h.1.resolve_left (not_not.mpr ht)
      exact (isQueryBoundP_bind (h1 t ht) fun v _ => ih v (by simpa [ht] using h.2 v)).mono (by omega)
    · exact (isQueryBoundP_bind (h0 t ht) fun v _ => ih v (by simpa [ht] using h.2 v)).mono (by omega)

private theorem isQueryBoundP_coinZero {ι : Type} {spec : OracleSpec ι}
    (f : QueryImpl unifSpec (OracleComp spec)) (P : ι → Bool)
    (hf : ∀ u, IsQueryBoundP (f u) (fun x => P x = true) 0) {α : Type} (m : ProbComp α) :
    IsQueryBoundP (simulateQ f m) (fun x => P x = true) 0 := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u _ ih => rw [simulateQ_bind, simulateQ_spec_query]; exact (isQueryBoundP_bind (hf u) fun v _ => ih v).mono (by omega)

private theorem isQueryBoundP_routeMPrimToSigDdh_gen {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (sP : SessPrimBundle ℓ Pt)
    (P₁ : (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)).Domain → Prop) [DecidablePred P₁]
    (P₂ : (PrimBaseSpec + sigAndDdhSpec).Domain → Bool)
    (hU : ∀ u, P₂ (.inl (.inl u)) = false ∧ ¬ P₁ (.inl u))
    (hS : ∀ spq, ¬ P₁ (.inr (.inl (.inr spq))))
    (hP : ∀ pq, P₂ (.inl (.inr pq)) = true ↔ P₁ (.inr (.inl (.inl pq))))
    (hSig : ∀ sq, P₂ (.inr (.inl sq)) = true ↔ P₁ (.inr (.inr (.inl sq))))
    (hDdh : ∀ dq, P₂ (.inr (.inr dq)) = true ↔ P₁ (.inr (.inr (.inr dq))))
    {α : Type} (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) α) {m : ℕ}
    (h : IsQueryBoundP X P₁ m) :
    IsQueryBoundP (simulateQ (routeMPrimToSigDdh ℓ Pt sP) X) (fun q => P₂ q = true) m :=
  isQueryBoundP_simulateQ_imp (routeMPrimToSigDdh ℓ Pt sP) P₁ P₂
    (fun t ht => by
      rcases t with u | ((pq | spq) | (sq | dq))
      · exact (isQueryBoundP_query_iff (spec := PrimBaseSpec + sigAndDdhSpec) _ (.inl (.inl u)) 0).2 (by simp [(hU u).1])
      · exact (isQueryBoundP_query_iff (spec := PrimBaseSpec + sigAndDdhSpec) _ (.inl (.inr pq)) 0).2 (fun hp => absurd ((hP pq).1 hp) ht)
      · exact isQueryBoundP_coinZero _ P₂ (fun u => (isQueryBoundP_query_iff (spec := PrimBaseSpec + sigAndDdhSpec) _ (.inl (.inl u)) 0).2 (by simp [(hU u).1])) _
      · exact (isQueryBoundP_query_iff (spec := PrimBaseSpec + sigAndDdhSpec) _ (.inr (.inl sq)) 0).2 (fun hs => absurd ((hSig sq).1 hs) ht)
      · exact (isQueryBoundP_query_iff (spec := PrimBaseSpec + sigAndDdhSpec) _ (.inr (.inr dq)) 0).2 (fun hd => absurd ((hDdh dq).1 hd) ht))
    (fun t ht => by
      rcases t with u | ((pq | spq) | (sq | dq))
      · exact absurd ht (hU u).2
      · exact (isQueryBoundP_query_iff (spec := PrimBaseSpec + sigAndDdhSpec) _ (.inl (.inr pq)) 1).2 (fun _ => Nat.zero_lt_one)
      · exact absurd ht (hS spq)
      · exact (isQueryBoundP_query_iff (spec := PrimBaseSpec + sigAndDdhSpec) _ (.inr (.inl sq)) 1).2 (fun _ => Nat.zero_lt_one)
      · exact (isQueryBoundP_query_iff (spec := PrimBaseSpec + sigAndDdhSpec) _ (.inr (.inr dq)) 1).2 (fun _ => Nat.zero_lt_one))
    X h

theorem isQueryBoundP_routeMPrimToSigDdh_sig_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (sP : SessPrimBundle ℓ Pt) {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) α) {m : ℕ}
    (h : IsQueryBoundP X (fun t => t matches .inr (.inr (.inl _))) m) :
    IsQueryBoundP (simulateQ (routeMPrimToSigDdh ℓ Pt sP) X) (fun q => isSigChalQuery q = true) m :=
  isQueryBoundP_routeMPrimToSigDdh_gen sP _ isSigChalQuery
    (fun _ => ⟨rfl, by simp⟩) (fun _ => by simp) (fun _ => by simp [isSigChalQuery])
    (fun _ => by simp [isSigChalQuery]) (fun _ => by simp [isSigChalQuery]) X h

theorem isQueryBoundP_routeMPrimToSigDdh_ddh_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (sP : SessPrimBundle ℓ Pt) {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) α) {m : ℕ}
    (h : IsQueryBoundP X (fun t => t matches .inr (.inr (.inr _))) m) :
    IsQueryBoundP (simulateQ (routeMPrimToSigDdh ℓ Pt sP) X) (fun q => isDdhChalQuery q = true) m :=
  isQueryBoundP_routeMPrimToSigDdh_gen sP _ isDdhChalQuery
    (fun _ => ⟨rfl, by simp⟩) (fun _ => by simp) (fun _ => by simp [isDdhChalQuery])
    (fun _ => by simp [isDdhChalQuery]) (fun _ => by simp [isDdhChalQuery]) X h

theorem isQueryBoundP_routeMPrimToSigDdh_prim_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (sP : SessPrimBundle ℓ Pt) {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) α) {m : ℕ}
    (h : IsQueryBoundP X (fun t => t matches .inr (.inl (.inl _))) m) :
    IsQueryBoundP (simulateQ (routeMPrimToSigDdh ℓ Pt sP) X) (fun q => isPrimQuery q = true) m :=
  isQueryBoundP_routeMPrimToSigDdh_gen sP _ isPrimQuery
    (fun _ => ⟨rfl, by simp⟩) (fun _ => by simp) (fun _ => by simp [isPrimQuery])
    (fun _ => by simp [isPrimQuery]) (fun _ => by simp [isPrimQuery]) X h

theorem isQueryBoundP_routeMPrimToPrimBase_prim_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (sP : SessPrimBundle ℓ Pt) {α : Type}
    (X : OracleComp (unifSpec + MPrimGA ℓ Pt) α) {m : ℕ}
    (h : IsQueryBoundP X (fun t => t matches .inr (.inl _)) m) :
    IsQueryBoundP (simulateQ (routeMPrimToPrimBase ℓ Pt sP) X) (fun q => isPrimQuery₀ q = true) m :=
  isQueryBoundP_simulateQ_imp (routeMPrimToPrimBase ℓ Pt sP) _ isPrimQuery₀
    (fun t ht => by
      rcases t with u | (pq | spq)
      · exact (isQueryBoundP_query_iff (spec := PrimBaseSpec) _ (.inl u) 0).2 (by simp [isPrimQuery₀])
      · exact absurd (by simp) ht
      · exact isQueryBoundP_coinZero _ isPrimQuery₀ (fun u => (isQueryBoundP_query_iff (spec := PrimBaseSpec) _ (.inl u) 0).2 (by simp [isPrimQuery₀])) _)
    (fun t ht => by
      rcases t with u | (pq | spq)
      · simp at ht
      · exact (isQueryBoundP_query_iff (spec := PrimBaseSpec) _ (.inr pq) 1).2 (fun _ => Nat.zero_lt_one)
      · simp at ht)
    X h

private theorem simulateQ_liftCoins_prob {ι : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec ProbComp) (f : QueryImpl unifSpec (OracleComp spec))
    (hf : ∀ u, simulateQ impl (f u) = query u) {α : Type} (m : ProbComp α) :
    simulateQ impl (simulateQ f m) = m := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, hf u]
    exact bind_congr fun v => ih v

/-- Exact challenger simulation identity for `routeMPrimToPrimBase`:
`simulateQ (primBaseImpl MP.P) ∘ simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) = simulateQ (simMPrimCoin ℓ Pt MP)`. -/
theorem simulateQ_primBaseImpl_routeMPrimToPrimBase (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) {α : Type} (X : OracleComp (unifSpec + MPrimGA ℓ Pt) α) :
    simulateQ (primBaseImpl MP.P) (simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) X) =
      simulateQ (simMPrimCoin ℓ Pt MP) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
    rcases t with u | (pq | spq)
    · dsimp only [routeMPrimToPrimBase, simMPrimCoin]; rw [simulateQ_oq]; exact bind_congr ih
    · dsimp only [routeMPrimToPrimBase, simMPrimCoin]; rw [simulateQ_oq]; exact bind_congr ih
    · dsimp only [routeMPrimToPrimBase, simMPrimCoin]
      rw [simulateQ_liftCoins_prob (primBaseImpl MP.P) _ (fun u => by rw [simulateQ_oq]; rfl)]
      exact bind_congr ih

private theorem simulateQ_stateful_liftCoins {σ α : Type} (P : Primitives)
    (chalS : QueryImpl sigAndDdhSpec (StateT σ ProbComp)) (m : ProbComp α) (s : σ) :
    (simulateQ (((primBaseImpl P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (fun u => (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl u)) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec u))) m)).run s =
      ((StateT.lift m : StateT σ ProbComp α)).run s := by
  induction m using OracleComp.inductionOn generalizing s with
  | pure _ => simp [StateT.run_lift]
  | query_bind u _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_oq, StateT.run_bind]
    simp only [QueryImpl.add_apply_inl]
    rw [primBaseImpl_liftTarget_inl_run, bind_map_left, StateT.run_lift, bind_assoc]
    exact bind_congr fun v => by rw [ih v s, StateT.run_lift]

/-- Stateful challenger factorization across `routeMPrimToSigDdh` (`GapSigEufCma`). -/
theorem simulateQ_stateful_routeMPrimToSigDdh (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {σ α : Type}
    (MP : ModelPrimBundle ℓ Pt) (chalS : QueryImpl sigAndDdhSpec (StateT σ ProbComp))
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) α) (s : σ) :
    let uImpl : QueryImpl unifSpec (StateT σ ProbComp) :=
      fun u => ((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) (.inl u)
    let mpLift : QueryImpl (MPrimGA ℓ Pt) (StateT σ ProbComp) :=
      (mprimProbImpl ℓ Pt MP).liftTarget (StateT σ ProbComp)
    (simulateQ (((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) X)).run s =
      (simulateQ (uImpl + (mpLift + chalS)) X).run s := by
  intro uImpl mpLift
  induction X using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind,
        simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with u | ((pq | spq) | cq)
    · dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]; exact bind_congr fun p => ih p.1 p.2
    · dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]; exact bind_congr fun p => ih p.1 p.2
    · dsimp only [routeMPrimToSigDdh]; rw [simulateQ_stateful_liftCoins MP.P chalS _ s]; exact bind_congr fun p => ih p.1 p.2
    · dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]; exact bind_congr fun p => ih p.1 p.2

/-- Stateless challenger factorization across `routeMPrimToSigDdh` (`GapDhWithSign`). -/
theorem simulateQ_stateless_routeMPrimToSigDdh (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {α : Type}
    (MP : ModelPrimBundle ℓ Pt) (chalImpl : QueryImpl sigAndDdhSpec ProbComp)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) α) :
    simulateQ (primBaseImpl MP.P + chalImpl) (simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) X) =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + (mprimProbImpl ℓ Pt MP + chalImpl)) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
    rcases t with u | ((pq | spq) | cq)
    · dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]; exact bind_congr ih
    · dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]; exact bind_congr ih
    · dsimp only [routeMPrimToSigDdh]
      rw [simulateQ_liftCoins_prob (primBaseImpl MP.P + chalImpl) _ (fun u => by rw [simulateQ_oq]; rfl)]
      exact bind_congr ih
    · dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]; exact bind_congr ih

def attachSupportProb {α β : Type} (m : ProbComp α) {P : α → Prop}
    (f : (a : α) → P a → β) (hP : ∀ a ∈ support m, P a) : ProbComp β :=
  let T : ProbComp { x : α // x ∈ support m } :=
    OracleComp.construct
      (C := fun y => (∀ a ∈ support y, a ∈ support m) → ProbComp { x : α // x ∈ support m })
      (fun a ha => pure ⟨a, ha a (by simp)⟩)
      (fun u _ rec hsub =>
        liftM (unifSpec.query u) >>= fun v =>
          rec v (fun a ha => hsub a ((mem_support_bind_iff _ _ _).2 ⟨v, by simp, ha⟩)))
      m (fun _ h => h)
  (fun s => f s.1 (hP s.1 s.2)) <$> T

private theorem id_map_attachSupportProb {α : Type} (m : ProbComp α) {P : α → Prop}
    (hP : ∀ a ∈ support m, P a) :
    Subtype.val <$> attachSupportProb m (fun a ha => (⟨a, ha⟩ : { a : α // P a })) hP = m := by
  unfold attachSupportProb; rw [Functor.map_map]
  suffices hId : ∀ (y : ProbComp α) (hsub : ∀ a ∈ support y, a ∈ support m),
      (fun s : { x : α // x ∈ support m } => s.1) <$>
        OracleComp.construct
          (C := fun z => (∀ a ∈ support z, a ∈ support m) → ProbComp { x : α // x ∈ support m })
          (fun a ha => pure ⟨a, ha a (by simp)⟩)
          (fun u _ rec hs => liftM (unifSpec.query u) >>= fun v => rec v (fun a ha => hs a ((mem_support_bind_iff _ _ _).2 ⟨v, by simp, ha⟩)))
          y hsub = y from hId m (fun _ h => h)
  intro y; induction y using OracleComp.inductionOn with
  | pure a => intro _; exact map_pure _ _
  | query_bind u mx ih =>
      intro hsub
      change (fun s : { x : α // x ∈ support m } => s.1) <$>
          (liftM (unifSpec.query u) >>= fun v =>
            OracleComp.construct
              (C := fun z => (∀ a ∈ support z, a ∈ support m) → ProbComp { x : α // x ∈ support m })
              (fun a ha => pure ⟨a, ha a (by simp)⟩)
              (fun u _ rec hs => liftM (unifSpec.query u) >>= fun v => rec v (fun a ha => hs a ((mem_support_bind_iff _ _ _).2 ⟨v, by simp, ha⟩)))
              (mx v) (fun a ha => hsub a ((mem_support_bind_iff _ _ _).2 ⟨v, by simp, ha⟩))) =
        liftM (unifSpec.query u) >>= mx
      rw [map_bind]; exact bind_congr fun v => ih v _

/-- Evaluate `unifSpec + specHonest W honestW` into `ProbComp` whenever `impl` produces `honestW`. -/
@[expose] def evalHonestProb {ι : Type} {W : OracleSpec ι}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    (impl : QueryImpl W ProbComp) (hHon : ∀ q a, a ∈ support (impl q) → honestW q a) :
    QueryImpl (unifSpec + specHonest W honestW) ProbComp
  | .inl u => (query (spec := unifSpec) u : ProbComp (unifSpec.Range u))
  | .inr q => attachSupportProb (impl q) (fun a ha => ⟨a, ha⟩) (hHon q)

theorem simulateQ_evalHonestProb_restrictHonest {ι : Type} {W : OracleSpec ι}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    (impl : QueryImpl W ProbComp) (hHon : ∀ q a, a ∈ support (impl q) → honestW q a)
    {α : Type} (Z : OracleComp (unifSpec + W) α) :
    simulateQ (evalHonestProb impl hHon) (simulateQ (restrictHonest honestW) Z) =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
    rcases t with u | q
    · dsimp only [restrictHonest]; rw [simulateQ_spec_query]; exact bind_congr ih
    · dsimp only [restrictHonest]; rw [simulateQ_map, simulateQ_spec_query]; dsimp only [evalHonestProb]
      rw [bind_map_left]; have hSub := id_map_attachSupportProb (impl q) (hHon q)
      simp only [QueryImpl.add_apply_inr]; conv_rhs => rw [← hSub, bind_map_left]
      exact bind_congr fun s => ih s.1

theorem simulateQ_stateless_eq_of_honest {ι : Type} {W : OracleSpec ι}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    (impl : QueryImpl W ProbComp) (hHon : ∀ q a, a ∈ support (impl q) → honestW q a)
    {α : Type} {X Y : OracleComp (unifSpec + W) α}
    (hEq : simulateQ (restrictHonest honestW) X = simulateQ (restrictHonest honestW) Y) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) X =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Y := by
  rw [← simulateQ_evalHonestProb_restrictHonest impl hHon X, ← simulateQ_evalHonestProb_restrictHonest impl hHon Y, hEq]

theorem coupPure_simMPrimCoin_of_honest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {α β : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + MPrimGA ℓ Pt) α} {Y : OracleComp (unifSpec + MPrimGA ℓ Pt) β}
    (hC : CoupPure Rel (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) X)
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) Y)) :
    CoupPure Rel (simulateQ (simMPrimCoin ℓ Pt MP) X) (simulateQ (simMPrimCoin ℓ Pt MP) Y) := by
  have hImplEq : simMPrimCoin ℓ Pt MP = QueryImpl.ofLift unifSpec ProbComp + mprimProbImpl ℓ Pt MP := by
    funext t; rcases t with _ | (_ | _) <;> rfl
  rw [hImplEq, ← simulateQ_evalHonestProb_restrictHonest (mprimProbImpl ℓ Pt MP) (mprimAnsHonest_of_mprimProbImpl hPt hP hSpqr) X,
      ← simulateQ_evalHonestProb_restrictHonest (mprimProbImpl ℓ Pt MP) (mprimAnsHonest_of_mprimProbImpl hPt hP hSpqr) Y]
  exact coupPure_simulateQ _ hC

theorem simulateQ_simMPrimCoin_eq_of_honest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {α : Type} {X Y : OracleComp (unifSpec + MPrimGA ℓ Pt) α}
    (hEq : simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) X =
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) Y) :
    simulateQ (simMPrimCoin ℓ Pt MP) X = simulateQ (simMPrimCoin ℓ Pt MP) Y :=
  CoupPure.eq (coupPure_simMPrimCoin_of_honest ℓ Pt hPt MP hP hSpqr (CoupPure.of_eq hEq))

/-! ## §3. Lifted 1-Stage & 2-Stage `MPrim` Kernels (`mprimEval1`, `mprimStage1`, `mprimStage2`) -/

/-- Embed `unifSpec + (primSpec + sigAndDdhSpec)` into `unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)`. -/
@[expose] def embedSigDdh (ℓ : ℕ) (Pt : Type) :
    QueryImpl (unifSpec + (primSpec + sigAndDdhSpec))
      (OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)))
  | .inl u => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inl u) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (unifSpec.Range u))
  | .inr (.inl pq) => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inr (.inl (.inl pq))) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (primSpec.Range pq))
  | .inr (.inr cq) => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inr (.inr cq)) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (sigAndDdhSpec.Range cq))

/-- Embed `unifSpec + primSpec` into `unifSpec + MPrimGA ℓ Pt`. -/
@[expose] def embedPrimOnly (ℓ : ℕ) (Pt : Type) :
    QueryImpl (unifSpec + primSpec) (OracleComp (unifSpec + MPrimGA ℓ Pt))
  | .inl u => (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) :
        OracleComp (unifSpec + MPrimGA ℓ Pt) (unifSpec.Range u))
  | .inr pq => (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inr (.inl pq)) :
        OracleComp (unifSpec + MPrimGA ℓ Pt) (primSpec.Range pq))

theorem simulateQ_routeMPrimToSigDdh_embedSigDdh (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (sP : SessPrimBundle ℓ Pt) {α : Type}
    (Z : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α) :
    simulateQ (routeMPrimToSigDdh ℓ Pt sP) (simulateQ (embedSigDdh ℓ Pt) Z) =
      simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
    rcases t with _ | (_ | _) <;> (dsimp only [embedSigDdh, routeUnifAssoc, routeMPrimToSigDdh]; rw [simulateQ_spec_query]; exact bind_congr ih)

theorem simulateQ_simMPrimCoin_embedPrimOnly (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) {α : Type} (Z : OracleComp (unifSpec + primSpec) α) :
    simulateQ (simMPrimCoin ℓ Pt MP) (simulateQ (embedPrimOnly ℓ Pt) Z) =
      simulateQ (primBaseImpl MP.P) Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
    rcases t with _ | _ <;> (dsimp only [embedPrimOnly, primBaseImpl, simMPrimCoin, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]; rw [simulateQ_spec_query]; exact bind_congr ih)

/-- 1-stage `MPrim`-preserving handle loop over `unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)`. -/
@[expose] def mprimHandleLoop (ℓ : ℕ) (Pt : Type) {ιG : Type} {G : OracleSpec ιG} {aOut : Type}
    {r : ℕ} (w : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) aOut) :
    ℕ → RAMSnapshot r → OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (aOut × RAMSnapshot r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r → OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (aOut × RAMSnapshot r))
    (fun b _ snap => pure (b, snap))
    (fun q _ rec fuel snap =>
      match q with
      | .inl u => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inl u) :
            OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (unifSpec.Range u)) >>= fun v => rec v fuel snap
      | .inr (.inl mpq) => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inr (.inl mpq)) :
            OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) ((MPrimGA ℓ Pt).Range mpq)) >>= fun a => rec a fuel snap
      | .inr (.inr kq) => match fuel with
          | 0 => pure (cAOut.defaultVal, snap)
          | fuel' + 1 => do
              let (respBits, snap') ← simulateQ (embedSigDdh ℓ Pt)
                (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none handleP (tStep kq) snap (game.encQ kq))
              rec (game.decR kq respBits) fuel' snap') oa

/-- Lifted 1-stage `MPrim` transducer evaluation (`sig_link`, `gdh_link`). -/
@[expose] def mprimEval1 (ℓ : ℕ) (Pt : Type) {ιG ιT : Type} {G : OracleSpec ιG}
    {T : OracleSpec ιT} {In Out : Type} (R : OracleRAMTransducer) (w : ℕ)
    (ws : TransducerWireSpec G (primSpec + sigAndDdhSpec) T In Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x : In) (qFuel : ℕ) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) Out := do
  let (_, snap₀) ← simulateQ (embedSigDdh ℓ Pt)
    (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r) (ws.cIn.encode x))
  let (b, snap₁) ← mprimHandleLoop ℓ Pt w R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa qFuel snap₀
  let (outBits, _) ← simulateQ (embedSigDdh ℓ Pt)
    (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin snap₁ (ws.cAOut.encode b))
  pure (ws.cOut.decodeOut outBits)

/-- 2-stage Stage-2 `MPrim`-preserving post-resume handle loop over `unifSpec + MPrimGA ℓ Pt`. -/
@[expose] def mprimCoinHandleLoop (ℓ : ℕ) (Pt : Type) {ιG : Type} {G : OracleSpec ιG} {aOut : Type}
    {r : ℕ} (w : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) aOut) :
    ℕ → RAMSnapshot r → OracleComp (unifSpec + MPrimGA ℓ Pt) (aOut × RAMSnapshot r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r → OracleComp (unifSpec + MPrimGA ℓ Pt) (aOut × RAMSnapshot r))
    (fun b _ snap => pure (b, snap))
    (fun q _ rec fuel snap =>
      match q with
      | .inl u => (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) :
            OracleComp (unifSpec + MPrimGA ℓ Pt) (unifSpec.Range u)) >>= fun v => rec v fuel snap
      | .inr (.inl mpq) => (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq) :
            OracleComp (unifSpec + MPrimGA ℓ Pt) ((MPrimGA ℓ Pt).Range mpq)) >>= fun a => rec a fuel snap
      | .inr (.inr kq) => match fuel with
          | 0 => pure (cAOut.defaultVal, snap)
          | fuel' + 1 => do
              let (respBits, snap') ← simulateQ (embedPrimOnly ℓ Pt)
                (evalRAMPhase (spec := primSpec) w RAMMacros.none handleP (tStep kq) snap (game.encQ kq))
              rec (game.decR kq respBits) fuel' snap') oa

/-- 2-stage Stage-1 `MPrim`-preserving loop over `unifSpec + MPrimGA ℓ Pt` (`Ch` polymorphic). -/
@[expose] def mprimCoinStage1Loop (ℓ : ℕ) (Pt : Type) {ιG : Type} {G : OracleSpec ιG}
    {Ch aOut : Type} {r : ℕ} (w : ℕ)
    (handlePreP : RAMProgram r) (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ)
    (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) aOut) :
    ℕ → RAMSnapshot r → OracleComp (unifSpec + MPrimGA ℓ Pt) (Ch × RAMTransducerMid (MPrimGA ℓ Pt + G) aOut r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r → OracleComp (unifSpec + MPrimGA ℓ Pt) (Ch × RAMTransducerMid (MPrimGA ℓ Pt + G) aOut r))
    (fun b _ snap => do
      let (chBits, snap') ← simulateQ (embedPrimOnly ℓ Pt)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none chDoneP tCD snap (cAOut.encode b))
      pure (cCh.decodeOut chBits, .done b snap'))
    (fun q cont rec fuel snap =>
      match q with
      | .inl u => (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) :
            OracleComp (unifSpec + MPrimGA ℓ Pt) (unifSpec.Range u)) >>= fun v => rec v fuel snap
      | .inr (.inl mpq) => (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq) :
            OracleComp (unifSpec + MPrimGA ℓ Pt) ((MPrimGA ℓ Pt).Range mpq)) >>= fun a => rec a fuel snap
      | .inr (.inr kq) => match fuel with
          | 0 => do
              let (chBits, snap') ← simulateQ (embedPrimOnly ℓ Pt)
                (evalRAMPhase (spec := primSpec) w RAMMacros.none chDoneP tCD snap (cAOut.encode cAOut.defaultVal))
              pure (cCh.decodeOut chBits, .done cAOut.defaultVal snap')
          | fuel' + 1 => do
              let (outBits, snap') ← simulateQ (embedPrimOnly ℓ Pt)
                (evalRAMPhase (spec := primSpec) w RAMMacros.none handlePreP (tPre kq) snap (game.encQ kq))
              match outBits with
              | true :: chBits => pure (cCh.decodeOut chBits, .paused (.inr kq) snap' cont)
              | false :: respBits => rec (game.decR kq respBits) fuel' snap'
              | [] => rec (game.decR kq []) fuel' snap') oa

/-- Lifted Stage-1 `MPrim` transducer evaluation (`shcr_link`). -/
@[expose] def mprimStage1 (ℓ : ℕ) (Pt : Type) {ιG ιT : Type} {G : OracleSpec ιG}
    {T : OracleSpec ιT} {In₁ Ch In₂ Out : Type} (R : TwoStageRAMTransducer) (w : ℕ)
    (ws : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x₁ : In₁) (qFuel₁ : ℕ) :
    OracleComp (unifSpec + MPrimGA ℓ Pt) (Ch × RAMTransducerMid (MPrimGA ℓ Pt + G) Bool R.r) := do
  let (_, snap₀) ← simulateQ (embedPrimOnly ℓ Pt)
    (evalRAMPhase (spec := primSpec) w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r) (ws.cIn₁.encode x₁))
  mprimCoinStage1Loop ℓ Pt w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD
    ws.game ws.cCh ws.cAOut oa qFuel₁ snap₀

/-- Lifted Stage-2 `MPrim` transducer evaluation (`shcr_link`, polymorphic in `In₂`). -/
@[expose] def mprimStage2 (ℓ : ℕ) (Pt : Type) {ιG ιT : Type} {G : OracleSpec ιG}
    {T : OracleSpec ιT} {In₁ Ch In₂ Out : Type} (R : TwoStageRAMTransducer) (w : ℕ)
    (ws : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (mid : RAMTransducerMid (MPrimGA ℓ Pt + G) Bool R.r) (x₂ : In₂) (qFuel₂ : ℕ) :
    OracleComp (unifSpec + MPrimGA ℓ Pt) Out :=
  match mid with
  | .done b snap => do
      let (outBits, _) ← simulateQ (embedPrimOnly ℓ Pt)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode x₂))
      pure (ws.cOut.decodeOut outBits)
  | .paused (.inr kq) snap cont => do
      let (respBits, snap₁) ← simulateQ (embedPrimOnly ℓ Pt)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.resumeP R.tRes snap (ws.cIn₂.encode x₂))
      let (b, snap₂) ← mprimCoinHandleLoop ℓ Pt w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game)
        ws.game ws.cAOut (cont (ws.game.decR kq respBits)) qFuel₂ snap₁
      let (outBits, _) ← simulateQ (embedPrimOnly ℓ Pt)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap₂ (ws.cAOut.encode b ++ ws.cIn₂.encode x₂))
      pure (ws.cOut.decodeOut outBits)
  | .paused (.inl _) _ _ => pure ws.cOut.defaultVal

/-! ### Exact kernel commutation for `mprimEval1` and `(mprimStage1, mprimStage2)` -/

private theorem runRAMHandleLoop_liftM_bind_local {ιG ιW : Type} {G : OracleSpec ιG}
    {W_chal : OracleSpec ιW} {α aOut : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    MainSecurity.runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
        ((liftM m : OracleComp (unifSpec + G) α) >>= k) fuel snap =
      (liftM m : OracleComp (unifSpec + W_chal) α) >>= fun a =>
        MainSecurity.runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut (k a) fuel snap := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u r ih =>
    change MainSecurity.runRAMHandleLoop w M handleP tStep game cAOut
        ((OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) (unifSpec.Range u)) >>=
          fun v => (liftM (r v) : OracleComp (unifSpec + G) α) >>= k) fuel snap =
      ((OracleSpec.query (spec := unifSpec + W_chal) (.inl u) : OracleComp (unifSpec + W_chal) (unifSpec.Range u)) >>=
        fun v => (liftM (r v) : OracleComp (unifSpec + W_chal) α) >>= fun a =>
          MainSecurity.runRAMHandleLoop w M handleP tStep game cAOut (k a) fuel snap)
    dsimp only [MainSecurity.runRAMHandleLoop]; simp only [OracleComp.construct_query_bind]; exact bind_congr ih

private theorem runRAMStage1Loop_liftM_bind_local {ιG ιW₁ : Type} {G : OracleSpec ιG}
    {W_chal₁ : OracleSpec ιW₁} {α Ch aOut : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros) (handlePreP : RAMProgram r) (tPre : G.Domain → ℕ)
    (chDoneP : RAMProgram r) (tCD : ℕ) (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    MainSecurity.runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut
        ((liftM m : OracleComp (unifSpec + G) α) >>= k) fuel snap =
      (liftM m : OracleComp (unifSpec + W_chal₁) α) >>= fun a =>
        MainSecurity.runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut (k a) fuel snap := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u r ih =>
    change MainSecurity.runRAMStage1Loop w M handlePreP tPre chDoneP tCD game cCh cAOut
        ((OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) (unifSpec.Range u)) >>=
          fun v => (liftM (r v) : OracleComp (unifSpec + G) α) >>= k) fuel snap =
      ((OracleSpec.query (spec := unifSpec + W_chal₁) (.inl u) : OracleComp (unifSpec + W_chal₁) (unifSpec.Range u)) >>=
        fun v => (liftM (r v) : OracleComp (unifSpec + W_chal₁) α) >>= fun a =>
          MainSecurity.runRAMStage1Loop w M handlePreP tPre chDoneP tCD game cCh cAOut (k a) fuel snap)
    dsimp only [MainSecurity.runRAMStage1Loop]; simp only [OracleComp.construct_query_bind]; exact bind_congr ih

private theorem simulateQ_stateful_routeUnifAssoc_liftM {σ α : Type} (P : Primitives)
    (chalS : QueryImpl sigAndDdhSpec (StateT σ ProbComp)) (m : ProbComp α) (s : σ) :
    (simulateQ (((primBaseImpl P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec)
          (liftM m : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α))).run s =
      (StateT.lift m : StateT σ ProbComp α).run s := by
  induction m using OracleComp.inductionOn generalizing s with
  | pure _ => simp [StateT.run_lift]
  | query_bind u r ih =>
    change (simulateQ (((primBaseImpl P).liftTarget (StateT σ ProbComp)) + chalS)
      (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec)
        ((query (spec := unifSpec + (primSpec + sigAndDdhSpec)) (.inl u) : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) _) >>=
          fun v => (liftM (r v) : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α)))).run s = _
    rw [simulateQ_bind, simulateQ_oq, routeUnifAssoc, simulateQ_bind, simulateQ_oq, StateT.run_bind]
    simp only [QueryImpl.add_apply_inl]
    rw [primBaseImpl_liftTarget_inl_run, bind_map_left, StateT.run_lift, bind_assoc]
    exact bind_congr fun v => by rw [ih v s, StateT.run_lift]

private theorem simulateQ_primBaseImpl_liftM_local {α : Type} (P : Primitives) (m : ProbComp α) :
    simulateQ (primBaseImpl P) (liftM m : OracleComp (unifSpec + primSpec) α) = m := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u r ih =>
    change simulateQ (primBaseImpl P)
      ((query (spec := unifSpec + primSpec) (.inl u) : OracleComp (unifSpec + primSpec) _) >>=
        fun v => (liftM (r v) : OracleComp (unifSpec + primSpec) α)) = _
    rw [simulateQ_bind, simulateQ_oq]; exact bind_congr ih

theorem simulateQ_stateful_routeMPrimToSigDdh_mprimEval1 (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιG ιT σ : Type} {G : OracleSpec ιG} {T : OracleSpec ιT} {In Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (chalS : QueryImpl sigAndDdhSpec (StateT σ ProbComp))
    (R : OracleRAMTransducer) (w : ℕ)
    (ws : TransducerWireSpec G (primSpec + sigAndDdhSpec) T In Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x : In) (qFuel : ℕ) (s₀ : σ) :
    (simulateQ (((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) (mprimEval1 ℓ Pt R w ws oa x qFuel))).run s₀ =
      (simulateQ (((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec)
          (R.evalKernel w RAMMacros.none ws
            (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G) oa) x qFuel))).run s₀ := by
  let envS := ((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS
  let tailMP (p : Bool × RAMSnapshot R.r) : OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) Out :=
    simulateQ (embedSigDdh ℓ Pt) (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin p.2 (ws.cAOut.encode p.1)) >>= fun q => pure (ws.cOut.decodeOut q.1)
  let tailOrig (p : Bool × RAMSnapshot R.r) : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) Out :=
    evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin p.2 (ws.cAOut.encode p.1) >>= fun q => pure (ws.cOut.decodeOut q.1)
  have hTailEq : ∀ p s, (simulateQ envS (simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) (tailMP p))).run s =
      (simulateQ envS (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (tailOrig p))).run s := fun p s => by
    dsimp only [tailMP, tailOrig]; simp only [simulateQ_bind, simulateQ_routeMPrimToSigDdh_embedSigDdh, simulateQ_pure]
  unfold mprimEval1 OracleRAMTransducer.evalKernel
  simp only [simulateQ_bind, simulateQ_routeMPrimToSigDdh_embedSigDdh, StateT.run_bind]
  refine bind_congr fun ⟨⟨_, snap₀⟩, s₁⟩ => ?_
  suffices hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (fuel : ℕ) (snap : RAMSnapshot R.r) (s : σ),
      (simulateQ envS (simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP)
        (mprimHandleLoop ℓ Pt w R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa' fuel snap >>= tailMP))).run s =
      (simulateQ envS (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec)
        (MainSecurity.runRAMHandleLoop w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
          (simulateQ (simMPrimAdv ℓ Pt MP G) oa') fuel snap >>= tailOrig))).run s by
    simpa only [tailMP, tailOrig, envS, simulateQ_bind, simulateQ_routeMPrimToSigDdh_embedSigDdh, StateT.run_bind] using hLoop oa qFuel snap₀ s₁
  intro oa'; induction oa' with
  | pure b => intro _ snap s; exact hTailEq (b, snap) s
  | queryBind q mx ih =>
    intro fuel snap s; rcases q with u | ((pq | spq) | kq)
    · dsimp only [mprimHandleLoop, MainSecurity.runRAMHandleLoop, OracleComp.construct_query_bind]
      change (simulateQ envS (simulateQ _ ((((query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inl u) : OracleComp _ _) >>= _) >>= tailMP)))).run s =
        (simulateQ envS (simulateQ _ ((((query (spec := unifSpec + (primSpec + sigAndDdhSpec)) (.inl u) : OracleComp _ _) >>= _) >>= tailOrig)))).run s
      rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_oq, simulateQ_bind, StateT.run_bind]
      dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]
      conv_rhs => rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, StateT.run_bind]; dsimp only [routeUnifAssoc]; rw [simulateQ_oq]
      exact bind_congr fun p => ih p.1 fuel snap p.2
    · change (simulateQ envS (simulateQ _ ((((query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inr (.inl (.inl pq))) : OracleComp _ _) >>= _) >>= tailMP)))).run s =
        (simulateQ envS (simulateQ _ (MainSecurity.runRAMHandleLoop _ _ _ _ _ _ ((liftM (primImpl MP.P pq) : OracleComp (unifSpec + G) _) >>= _) fuel snap >>= tailOrig))).run s
      rw [runRAMHandleLoop_liftM_bind_local, bind_assoc, bind_assoc]
      conv_lhs => rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, StateT.run_bind]; dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]
      conv_rhs => rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_stateful_routeUnifAssoc_liftM MP.P chalS (primImpl MP.P pq) s]
      exact bind_congr fun p => ih p.1 fuel snap p.2
    · change (simulateQ envS (simulateQ _ ((((query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inr (.inl (.inr spq))) : OracleComp _ _) >>= _) >>= tailMP)))).run s =
        (simulateQ envS (simulateQ _ (MainSecurity.runRAMHandleLoop _ _ _ _ _ _ ((liftM (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq) : OracleComp (unifSpec + G) _) >>= _) fuel snap >>= tailOrig))).run s
      rw [runRAMHandleLoop_liftM_bind_local, bind_assoc, bind_assoc]
      conv_lhs => rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, StateT.run_bind]; dsimp only [routeMPrimToSigDdh]; rw [simulateQ_stateful_liftCoins MP.P chalS _ s]
      conv_rhs => rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_stateful_routeUnifAssoc_liftM MP.P chalS _ s]
      exact bind_congr fun p => ih p.1 fuel snap p.2
    · cases fuel with
      | zero => exact hTailEq (ws.cAOut.defaultVal, snap) s
      | succ fuel' =>
        change (simulateQ envS (simulateQ _ (((simulateQ (embedSigDdh ℓ Pt) _ >>= _) >>= tailMP)))).run s =
          (simulateQ envS (simulateQ _ (((evalRAMPhase _ _ _ _ _ _ >>= _) >>= tailOrig)))).run s
        rw [bind_assoc, bind_assoc]
        conv_lhs => rw [simulateQ_bind, simulateQ_routeMPrimToSigDdh_embedSigDdh, simulateQ_bind, StateT.run_bind]
        conv_rhs => rw [simulateQ_bind, simulateQ_bind, StateT.run_bind]
        exact bind_congr fun ⟨⟨respBits, snap'⟩, s'⟩ => ih (ws.game.decR kq respBits) fuel' snap' s'

theorem simulateQ_stateless_routeMPrimToSigDdh_mprimEval1 (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT} {In Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (chalImpl : QueryImpl sigAndDdhSpec ProbComp)
    (R : OracleRAMTransducer) (w : ℕ)
    (ws : TransducerWireSpec G (primSpec + sigAndDdhSpec) T In Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x : In) (qFuel : ℕ) :
    simulateQ (primBaseImpl MP.P + chalImpl)
        (simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) (mprimEval1 ℓ Pt R w ws oa x qFuel)) =
      simulateQ (primBaseImpl MP.P + chalImpl)
        (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec)
          (R.evalKernel w RAMMacros.none ws
            (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G) oa) x qFuel)) := by
  let chalS : QueryImpl sigAndDdhSpec (StateT Unit ProbComp) := chalImpl.liftTarget (StateT Unit ProbComp)
  have hLiftEq : ∀ Z : OracleComp (PrimBaseSpec + sigAndDdhSpec) Out,
      Prod.fst <$> (simulateQ (((primBaseImpl MP.P).liftTarget (StateT Unit ProbComp)) + chalS) Z).run () =
        simulateQ (primBaseImpl MP.P + chalImpl) Z := fun Z => by
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, simulateQ_bind, simulateQ_spec_query]
      rcases q with bq | cq
      · simp only [QueryImpl.add_apply_inl]; change (StateT.lift _).run () >>= _ = _
        simp only [StateT.run_lift, bind_assoc, pure_bind]; exact bind_congr ih
      · simp only [QueryImpl.add_apply_inr]; change (StateT.lift _).run () >>= _ = _
        simp only [StateT.run_lift, bind_assoc, pure_bind]; exact bind_congr ih
  rw [← hLiftEq, ← hLiftEq, simulateQ_stateful_routeMPrimToSigDdh_mprimEval1 ℓ Pt MP chalS R w ws oa x qFuel ()]

/-- Coupling relation between `R.eval1Kernel` mid-states (over `G`) and `mprimStage1` mid-states
(over `MPrimGA ℓ Pt + G`). -/
@[expose] def MPrimMidRel (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ιG : Type} {G : OracleSpec ιG} {r : ℕ}
    (MP : ModelPrimBundle ℓ Pt) :
    RAMTransducerMid G Bool r → RAMTransducerMid (MPrimGA ℓ Pt + G) Bool r → Prop
  | .done b₁ s₁, .done b₂ s₂ => b₁ = b₂ ∧ s₁ = s₂
  | .paused t₁ s₁ cont₁, .paused (.inr t₂) s₂ cont₂ =>
      ∃ h : t₁ = t₂, s₁ = s₂ ∧ ∀ resp, cont₁ resp = simulateQ (simMPrimAdv ℓ Pt MP G) (cont₂ (h ▸ resp))
  | _, _ => False

theorem coupPure_simMPrimCoin_mprimStage1 (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT} {In₁ Ch In₂ Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (R : TwoStageRAMTransducer) (w : ℕ)
    (ws : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x₁ : In₁) (qFuel₁ : ℕ) :
    CoupPure (fun x y => x.1 = y.1 ∧ MPrimMidRel ℓ Pt MP x.2 y.2)
      (simulateQ (primBaseImpl MP.P)
        (R.eval1Kernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G) oa) x₁ qFuel₁))
      (simulateQ (simMPrimCoin ℓ Pt MP) (mprimStage1 ℓ Pt R w ws oa x₁ qFuel₁)) := by
  unfold TwoStageRAMTransducer.eval1Kernel mprimStage1
  rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]
  refine CoupPure.bind (CoupPure.refl _) fun ⟨_, snap₀⟩ _ hEq0 => ?_; cases hEq0
  have hDone : ∀ (b : Bool) (snap : RAMSnapshot R.r),
      let step := evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap (ws.cAOut.encode b)
      CoupPure (fun x y => x.1 = y.1 ∧ MPrimMidRel ℓ Pt MP x.2 y.2)
        (simulateQ (primBaseImpl MP.P) (step >>= fun p => pure (ws.cCh.decodeOut p.1, (RAMTransducerMid.done b p.2 : RAMTransducerMid G Bool R.r))))
        (simulateQ (simMPrimCoin ℓ Pt MP) (simulateQ (embedPrimOnly ℓ Pt) step >>= fun p => pure (ws.cCh.decodeOut p.1, (RAMTransducerMid.done b p.2 : RAMTransducerMid (MPrimGA ℓ Pt + G) Bool R.r)))) := fun b snap => by
    dsimp only; rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]
    refine CoupPure.bind (CoupPure.refl _) ?_
    rintro ⟨chBits, snap'⟩ ⟨_, _⟩ h; cases h; simp only [simulateQ_pure]
    exact CoupPure.pure ⟨rfl, rfl, rfl⟩
  suffices hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (fuel : ℕ) (snap : RAMSnapshot R.r),
      CoupPure (fun x y => x.1 = y.1 ∧ MPrimMidRel ℓ Pt MP x.2 y.2)
        (simulateQ (primBaseImpl MP.P) (MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK ws.game)
          R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (simulateQ (simMPrimAdv ℓ Pt MP G) oa') fuel snap))
        (simulateQ (simMPrimCoin ℓ Pt MP) (mprimCoinStage1Loop ℓ Pt w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game)
          R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa' fuel snap)) from hLoop oa qFuel₁ snap₀
  intro oa'; induction oa' with
  | pure b => intro _ snap; exact hDone b snap
  | queryBind q mx ih =>
    intro fuel snap; rcases q with u | ((pq | spq) | kq)
    · change CoupPure _ (simulateQ _ ((query (spec := unifSpec + primSpec) (.inl u) : OracleComp _ _) >>= _))
        (simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) : OracleComp _ _) >>= _))
      rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, simulateQ_oq]
      exact CoupPure.bind (CoupPure.refl _) fun v _ h => by subst h; exact ih v fuel snap
    · change CoupPure _ (simulateQ _ (MainSecurity.runRAMStage1Loop _ _ _ _ _ _ _ _ _ ((liftM (primImpl MP.P pq) : OracleComp (unifSpec + G) _) >>= _) fuel snap))
        (simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inr (.inl pq)) : OracleComp _ _) >>= _))
      rw [runRAMStage1Loop_liftM_bind_local, simulateQ_bind, simulateQ_primBaseImpl_liftM_local, simulateQ_bind, simulateQ_oq]
      exact CoupPure.bind (CoupPure.refl _) fun v _ h => by subst h; exact ih v fuel snap
    · change CoupPure _ (simulateQ _ (MainSecurity.runRAMStage1Loop _ _ _ _ _ _ _ _ _ ((liftM (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq) : OracleComp (unifSpec + G) _) >>= _) fuel snap))
        (simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inr (.inr spq)) : OracleComp _ _) >>= _))
      rw [runRAMStage1Loop_liftM_bind_local, simulateQ_bind, simulateQ_primBaseImpl_liftM_local, simulateQ_bind, simulateQ_oq]
      exact CoupPure.bind (CoupPure.refl _) fun v _ h => by subst h; exact ih v fuel snap
    · cases fuel with
      | zero => exact hDone ws.cAOut.defaultVal snap
      | succ fuel' =>
        change CoupPure _ (simulateQ _ (evalRAMPhase _ _ _ _ _ _ >>= _)) (simulateQ _ (simulateQ (embedPrimOnly ℓ Pt) _ >>= _))
        rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]
        refine CoupPure.bind (CoupPure.refl _) fun ⟨outBits, snap'⟩ _ hEq => ?_; cases hEq
        rcases outBits with _ | ⟨hd, tl⟩
        · exact ih (ws.game.decR kq []) fuel' snap'
        · cases hd
          · exact ih (ws.game.decR kq tl) fuel' snap'
          · simp only [simulateQ_pure]; exact CoupPure.pure ⟨rfl, rfl, rfl, fun _ => rfl⟩

private theorem simulateQ_simMPrimCoin_mprimCoinHandleLoop (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} {G : OracleSpec ιG} {aOut : Type} {r : ℕ}
    (MP : ModelPrimBundle ℓ Pt) (w : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) aOut) :
    ∀ (fuel : ℕ) (snap : RAMSnapshot r),
      simulateQ (primBaseImpl MP.P)
          (MainSecurity.runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none handleP tStep game cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP G) oa) fuel snap) =
        simulateQ (simMPrimCoin ℓ Pt MP) (mprimCoinHandleLoop ℓ Pt w handleP tStep game cAOut oa fuel snap) := by
  induction oa with
  | pure _ => intro _ _; rfl
  | queryBind q mx ih =>
    intro fuel snap; rcases q with u | ((pq | spq) | kq)
    · change simulateQ _ ((query (spec := unifSpec + primSpec) (.inl u) : OracleComp _ _) >>= _) =
        simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) : OracleComp _ _) >>= _)
      rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, simulateQ_oq]; exact bind_congr fun v => ih v fuel snap
    · change simulateQ _ (MainSecurity.runRAMHandleLoop _ _ _ _ _ _ ((liftM (primImpl MP.P pq) : OracleComp (unifSpec + G) _) >>= _) fuel snap) =
        simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inr (.inl pq)) : OracleComp _ _) >>= _)
      rw [runRAMHandleLoop_liftM_bind_local, simulateQ_bind, simulateQ_primBaseImpl_liftM_local, simulateQ_bind, simulateQ_oq]
      exact bind_congr fun v => ih v fuel snap
    · change simulateQ _ (MainSecurity.runRAMHandleLoop _ _ _ _ _ _ ((liftM (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq) : OracleComp (unifSpec + G) _) >>= _) fuel snap) =
        simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inr (.inr spq)) : OracleComp _ _) >>= _)
      rw [runRAMHandleLoop_liftM_bind_local, simulateQ_bind, simulateQ_primBaseImpl_liftM_local, simulateQ_bind, simulateQ_oq]
      exact bind_congr fun v => ih v fuel snap
    · cases fuel with
      | zero => rfl
      | succ fuel' =>
        change simulateQ _ (evalRAMPhase _ _ _ _ _ _ >>= _) = simulateQ _ (simulateQ (embedPrimOnly ℓ Pt) _ >>= _)
        rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]
        exact bind_congr fun p => ih (game.decR kq p.1) fuel' p.2

theorem simulateQ_simMPrimCoin_mprimStage2 (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT} {In₁ Ch In₂ Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (R : TwoStageRAMTransducer) (w : ℕ)
    (ws : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    {mid₁ : RAMTransducerMid G Bool R.r} {mid₂ : RAMTransducerMid (MPrimGA ℓ Pt + G) Bool R.r}
    (hMid : MPrimMidRel ℓ Pt MP mid₁ mid₂) (x₂ : In₂) (qFuel₂ : ℕ) :
    simulateQ (primBaseImpl MP.P) (R.eval2Kernel w RAMMacros.none ws mid₁ x₂ qFuel₂) =
      simulateQ (simMPrimCoin ℓ Pt MP) (mprimStage2 ℓ Pt R w ws mid₂ x₂ qFuel₂) := by
  rcases mid₁ with ⟨b₁, s₁⟩ | ⟨t₁, s₁, cont₁⟩ <;> rcases mid₂ with ⟨b₂, s₂⟩ | ⟨t₂ | t₂, s₂, cont₂⟩ <;> try exact False.elim hMid
  · obtain ⟨rfl, rfl⟩ := hMid; dsimp only [TwoStageRAMTransducer.eval2Kernel, mprimStage2]
    rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]; rfl
  · obtain ⟨rfl, rfl, hCont⟩ := hMid; dsimp only [TwoStageRAMTransducer.eval2Kernel, mprimStage2]
    rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]
    refine bind_congr fun ⟨respBits, snap₁⟩ => ?_
    rw [simulateQ_bind, simulateQ_bind, hCont (ws.game.decR t₁ respBits), simulateQ_simMPrimCoin_mprimCoinHandleLoop]
    refine bind_congr fun ⟨b, snap₂⟩ => ?_
    rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]; rfl

/-! ## §4. `eqOnAnsAt` Transfer on `oa_mp` Across `mprimEval1`, `mprimStage1`, and `mprimStage2` -/

private theorem allGameQueriesFit_of_liftM_bind {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {α β : Type} {n : ℕ} {m : ProbComp α} {k : α → OracleComp (unifSpec + G) β}
    (h : AllGameQueriesFit n ((liftM m : OracleComp (unifSpec + G) α) >>= k)) {a : α} (ha : a ∈ support m) :
    AllGameQueriesFit n (k a) := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha; simpa using h
  | query_bind _ mx ih =>
      rcases (mem_support_bind_iff _ _ _).1 ha with ⟨v, _, hav⟩
      change ∀ v', AllGameQueriesFit n ((liftM (mx v') : OracleComp (unifSpec + G) α) >>= k) at h
      exact ih v (h v) hav

theorem advGameBounded_step_mprimAnsHonest {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {MP : ModelPrimBundle ℓ Pt} {game : GameWireCodec G} {qFuel n : ℕ} {counts : Fin 2 → ℕ}
    {mpq : (MPrimGA ℓ Pt).Domain}
    {mx : (MPrimGA ℓ Pt).Range mpq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool}
    (hBnd : AdvGameBounded game qFuel counts n
      (simulateQ (simMPrimAdv ℓ Pt MP G)
        (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inl mpq)) mx)))
    {a : (MPrimGA ℓ Pt).Range mpq} (hHon : MPrimAnsHonest ℓ Pt MP mpq a) :
    AdvGameBounded game qFuel counts n (simulateQ (simMPrimAdv ℓ Pt MP G) (mx a)) := by
  obtain ⟨hTot, hK, hFit⟩ := hBnd
  have hLiftMem : ∀ {m : ProbComp ((MPrimGA ℓ Pt).Range mpq)}, a ∈ support m →
      a ∈ support (liftM m : OracleComp (unifSpec + G) ((MPrimGA ℓ Pt).Range mpq)) := fun {m} hm => by
    induction m using OracleComp.inductionOn with
    | pure _ => simpa using hm
    | query_bind u m0 ih =>
      rcases (mem_support_bind_iff _ _ _).1 hm with ⟨v, _, hv⟩
      change a ∈ support ((query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) (unifSpec.Range u)) >>= fun v' => liftM (m0 v'))
      rw [mem_support_bind_iff]; exact ⟨v, by simp, ih v hv⟩
  have hGen : ∀ (m : ProbComp ((MPrimGA ℓ Pt).Range mpq)), a ∈ support m →
      IsQueryBoundP ((liftM m : OracleComp (unifSpec + G) _) >>= fun v => simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) (fun q => q.isRight = true) qFuel →
      (∀ k, IsQueryBoundP ((liftM m : OracleComp (unifSpec + G) _) >>= fun v => simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) (fun q => isGameKind game k.val q = true) (counts k)) →
      AllGameQueriesFit n ((liftM m : OracleComp (unifSpec + G) _) >>= fun v => simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) →
      AdvGameBounded game qFuel counts n (simulateQ (simMPrimAdv ℓ Pt MP G) (mx a)) := fun m ha ht hk hf =>
    ⟨isQueryBoundP_of_bind_right_mem_support (liftM m : OracleComp (unifSpec + G) _) (fun v => simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) _ (hLiftMem ha) ht,
     fun k => isQueryBoundP_of_bind_right_mem_support (liftM m : OracleComp (unifSpec + G) _) (fun v => simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) _ (hLiftMem ha) (hk k),
     allGameQueriesFit_of_liftM_bind hf ha⟩
  rcases mpq with pq | spq
  · exact hGen (primImpl MP.P pq) hHon.1 hTot hK hFit
  · exact hGen (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq) hHon.1 hTot hK hFit

theorem advGameBounded_step_inl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {MP : ModelPrimBundle ℓ Pt} {game : GameWireCodec G} {qFuel n : ℕ} {counts : Fin 2 → ℕ}
    {u : ℕ} {mx : unifSpec.Range u → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool}
    (hBnd : AdvGameBounded game qFuel counts n
      (simulateQ (simMPrimAdv ℓ Pt MP G)
        (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inl u) mx)))
    (v : unifSpec.Range u) :
    AdvGameBounded game qFuel counts n (simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) := by
  have hSim : simulateQ (simMPrimAdv ℓ Pt MP G) (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inl u) mx) =
      (liftM ((unifSpec + G).query (.inl u)) >>= fun w => simulateQ (simMPrimAdv ℓ Pt MP G) (mx w)) := rfl
  rw [hSim] at hBnd
  obtain ⟨hTot, hK, hFit⟩ := hBnd; rw [isQueryBoundP_query_bind_iff] at hTot
  refine ⟨by simpa using hTot.2 v, fun k => ?_, hFit v⟩
  have hk := hK k; rw [isQueryBoundP_query_bind_iff] at hk; simpa [isGameKind] using hk.2 v

theorem advGameBounded_step_game {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {MP : ModelPrimBundle ℓ Pt} {game : GameWireCodec G} {qFuel n : ℕ} {counts : Fin 2 → ℕ}
    (hKindLt : ∀ t : G.Domain, game.kind t < 2)
    {kq : G.Domain} {mx : G.Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool}
    (hBnd : AdvGameBounded game qFuel counts n
      (simulateQ (simMPrimAdv ℓ Pt MP G)
        (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr kq)) mx))) :
    let k : Fin 2 := ⟨game.kind kq, hKindLt kq⟩
    0 < qFuel ∧ 0 < counts k ∧ (BitCodec.encode kq).length ≤ n ∧
      ∀ resp, AdvGameBounded game (qFuel - 1) (Function.update counts k (counts k - 1)) n
        (simulateQ (simMPrimAdv ℓ Pt MP G) (mx resp)) := by
  intro k
  have hSim : simulateQ (simMPrimAdv ℓ Pt MP G) (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr kq)) mx) =
      (liftM ((unifSpec + G).query (.inr kq)) >>= fun w => simulateQ (simMPrimAdv ℓ Pt MP G) (mx w)) := rfl
  rw [hSim] at hBnd
  obtain ⟨hTot, hK, hFit⟩ := hBnd; rw [isQueryBoundP_query_bind_iff] at hTot
  simp only [Sum.isRight_inr, ↓reduceIte, not_true_eq_false, false_or] at hTot
  have hk0 := hK k; rw [isQueryBoundP_query_bind_iff] at hk0
  simp only [show isGameKind game k.val (.inr kq) = true by simp [isGameKind, k], ↓reduceIte, not_true_eq_false, false_or] at hk0
  change (BitCodec.encode kq).length ≤ n ∧ ∀ resp, AllGameQueriesFit n _ at hFit
  refine ⟨hTot.1, hk0.1, hFit.1, fun resp => ⟨hTot.2 resp, fun k' => ?_, hFit.2 resp⟩⟩
  by_cases hkk : k' = k
  · subst hkk; simpa only [Function.update_self] using hk0.2 resp
  · rw [Function.update_of_ne hkk]; have hk' := hK k'; rw [isQueryBoundP_query_bind_iff] at hk'
    have hkFalse : isGameKind game k'.val (.inr kq) = false := by
      simp only [isGameKind, decide_eq_false_iff_not]; exact fun hEq => hkk (Fin.ext hEq.symm)
    simpa only [hkFalse, Bool.false_eq_true, ↓reduceIte] using hk'.2 resp

private theorem support_embedSigDdh_restrictHonest {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt}
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) {α : Type}
    (Z : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α) {x : α}
    (hx : x ∈ support (simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (simulateQ (embedSigDdh ℓ Pt) Z))) :
    x ∈ Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest SigDdhAnsHonest Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; simp [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest]
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind] at hx
    dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest]
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with u | (pq | cq)
    · dsimp only [embedSigDdh] at hx; rw [simulateQ_spec_query] at hx
      dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest]
      rw [mem_support_bind_iff] at hx ⊢; obtain ⟨v, _, hxv⟩ := hx; exact ⟨v, by simp, ih v hxv⟩
    · dsimp only [embedSigDdh] at hx; rw [simulateQ_spec_query] at hx; dsimp only [restrictHonest] at hx
      rw [bind_map_left, mem_support_bind_iff] at hx; obtain ⟨⟨a, ha⟩, _, hxa⟩ := hx
      dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest]
      rw [bind_map_left, mem_support_bind_iff]; exact ⟨⟨a, mprimAnsHonest_primAnsHonest hP hSpqr ha⟩, by simp, ih a hxa⟩
    · dsimp only [embedSigDdh] at hx; rw [simulateQ_spec_query] at hx; dsimp only [restrictHonest] at hx
      rw [bind_map_left, mem_support_bind_iff] at hx; obtain ⟨⟨a, ha⟩, _, hxa⟩ := hx
      dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest]
      rw [bind_map_left, mem_support_bind_iff]; exact ⟨⟨a, ha.1⟩, by simp, ih a hxa⟩

private theorem support_embedPrimOnly_restrictHonest {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt}
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) {α : Type}
    (Z : OracleComp (unifSpec + primSpec) α) {x : α}
    (hx : x ∈ support (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (simulateQ (embedPrimOnly ℓ Pt) Z))) :
    x ∈ Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest PrimAnsHonest Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; simp [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest]
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind] at hx
    dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest]
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with u | pq
    · dsimp only [embedPrimOnly] at hx; rw [simulateQ_spec_query] at hx
      dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest]
      rw [mem_support_bind_iff] at hx ⊢; obtain ⟨v, _, hxv⟩ := hx; exact ⟨v, by simp, ih v hxv⟩
    · dsimp only [embedPrimOnly] at hx; rw [simulateQ_spec_query] at hx; dsimp only [restrictHonest] at hx
      rw [bind_map_left, mem_support_bind_iff] at hx; obtain ⟨⟨a, ha⟩, _, hxa⟩ := hx
      dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest]
      rw [bind_map_left, mem_support_bind_iff]; exact ⟨⟨a, mprimAnsHonest_primAnsHonest hP hSpqr ha⟩, by simp, ih a hxa⟩

/-- Transfers `eqOnAnsAt (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) X_B Y_B` across `mprimEval1`
under `MPrimSigDdhHonest ℓ Pt MP` whenever `Y_B` satisfies `AdvGameBounded` after `simMPrimAdv` and
`R` satisfies `RAMHandleChainHonestResp`. -/
theorem mprimEval1_honest_congr_adv (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ιT : Type} {T : OracleSpec ιT} {In Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R : OracleRAMTransducer) (w n qFuel : ℕ) (counts : Fin 2 → ℕ)
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) T In Unit Bool Out)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hKind : ws.game.kind = fun t => (keyIndQueryKind t).val)
    {honestIn : In → Prop}
    (hHonChain : RAMHandleChainHonestResp ws R w RAMMacros.none 2 qFuel counts n honestIn SigDdhAnsHonest)
    {X_B Y_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hEqB : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) X_B Y_B)
    (hBnd : AdvGameBounded ws.game qFuel counts n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) Y_B))
    {x : In} (hx : honestIn x) :
    simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (mprimEval1 ℓ Pt R w ws X_B x qFuel) =
      simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (mprimEval1 ℓ Pt R w ws Y_B x qFuel) := by
  have hKindLt : ∀ t : KeyIndQuery S, ws.game.kind t < 2 := fun t => by rw [hKind]; exact (keyIndQueryKind t).isLt
  unfold mprimEval1; simp only [simulateQ_bind]
  refine bind_congr_of_forall_mem_support _ fun ⟨_, snap₀⟩ hMem0 => ?_
  have hLoop0 := hHonChain x hx _ (support_embedSigDdh_restrictHonest hP hSpqr _ hMem0)
  suffices hLoop : ∀ (oa₁ oa₂ : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) oa₁ oa₂ →
      AdvGameBounded ws.game fuel rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa₂) →
      RAMHandleLoopHonestResp ws R w RAMMacros.none 2 n SigDdhAnsHonest fuel rem snap →
      simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (mprimHandleLoop ℓ Pt w R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa₁ fuel snap) =
      simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (mprimHandleLoop ℓ Pt w R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa₂ fuel snap) by
    rw [hLoop X_B Y_B qFuel counts snap₀ hEqB hBnd hLoop0]
  intro oa₁; induction oa₁ with
  | pure _ => intro _ _ _ _ hEq _ _; have hEq' := eqOnAnsAt_pure_left hEq; subst hEq'; rfl
  | queryBind q k₁ ih =>
    intro oa₂ fuel rem snap hEq hB hHR; rcases q with u | (mpq | kq)
    · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      change simulateQ _ ((query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inl u) : OracleComp _ _) >>= _) =
        simulateQ _ ((query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inl u) : OracleComp _ _) >>= _)
      rw [simulateQ_bind, simulateQ_bind]; exact bind_congr fun v => ih v (k₂ v) fuel rem snap (hk v) (advGameBounded_step_inl hB v) hHR
    · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      change simulateQ _ ((query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inr (.inl mpq)) : OracleComp _ _) >>= _) =
        simulateQ _ ((query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inr (.inl mpq)) : OracleComp _ _) >>= _)
      rw [simulateQ_bind, simulateQ_bind, simulateQ_oq]; dsimp only [restrictHonest]; rw [bind_map_left, bind_map_left]
      exact bind_congr fun s => ih s.1 (k₂ s.1) fuel rem snap
        (hk s.1 ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq s.1).2 (mprimAnsHonest_shortAnsAt mpq s.1 s.2)))
        (advGameBounded_step_mprimAnsHonest hB s.2) hHR
    · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      cases fuel with
      | zero => rfl
      | succ fuel' =>
        obtain ⟨_, hkPos, hFitQ, hBNext⟩ := advGameBounded_step_game hKindLt hB
        change simulateQ _ (simulateQ (embedSigDdh ℓ Pt) _ >>= _) = simulateQ _ (simulateQ (embedSigDdh ℓ Pt) _ >>= _)
        rw [simulateQ_bind, simulateQ_bind]
        refine bind_congr_of_forall_mem_support _ fun ⟨respBits, snap'⟩ hMem => ?_
        obtain ⟨hCanR, hLenR, hHR'⟩ := hHR kq ⟨ws.game.kind kq, hKindLt kq⟩ rfl hkPos (by rwa [hGameEnc]) _ (support_embedSigDdh_restrictHonest hP hSpqr _ hMem)
        exact ih _ _ fuel' _ snap' (hk _ (by rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff, ← hCanR]; exact hLenR)) (hBNext _) hHR'

/-- Coupled `eqOnAnsAt` relation on 2-stage `mprimStage1` mid-states carrying post-pause honest
response invariants. -/
@[expose] def MPrimMidEqAt (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ιT : Type} {T : OracleSpec ιT} {In₁ Ch In₂ Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (R : TwoStageRAMTransducer) (w n qFuel₂ : ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (honestIn₂ : Ch → In₂ → Prop) (ch : Ch) :
    RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r →
    RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r → Prop
  | .done b₁ s₁, .done b₂ s₂ => b₁ = b₂ ∧ s₁ = s₂
  | .paused (.inr kq₁) s₁ cont₁, .paused (.inr kq₂) s₂ cont₂ =>
      ∃ (h : kq₁ = kq₂) (rem : Fin 2 → ℕ), s₁ = s₂ ∧
        RAMStage2PausedHonestResp ws R w RAMMacros.none 2 qFuel₂ rem n honestIn₂ PrimAnsHonest ch kq₁ s₁ ∧
        ∀ resp,
          AdvGameBounded ws.game qFuel₂ rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (cont₂ (h ▸ resp))) ∧
          (ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (.inr kq₁) resp →
            eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (cont₁ resp) (cont₂ (h ▸ resp)))
  | _, _ => False

theorem mprimStage1_honest_coup_adv (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ιT : Type} {T : OracleSpec ιT} {In₁ Ch In₂ Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R : TwoStageRAMTransducer) (w n qFuel₁ qFuel₂ : ℕ) (counts : Fin 2 → ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (hGameEnc : ws.game.encQ = BitCodec.encode) (hKind : ws.game.kind = fun t => (keyIndQueryKind t).val)
    {honestIn₁ : In₁ → Prop} {honestIn₂ : Ch → In₂ → Prop} {chOK : Ch → Prop}
    (hHonChain : RAMStage1ChainHonestResp ws R w RAMMacros.none 2 qFuel₁ qFuel₂ counts n honestIn₁ honestIn₂ PrimAnsHonest PrimAnsHonest chOK)
    (hFuelLe : qFuel₁ ≤ qFuel₂)
    {X_B Y_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hEqB : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) X_B Y_B)
    (hBnd : AdvGameBounded ws.game qFuel₁ counts n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) Y_B))
    {x₁ : In₁} (hx₁ : honestIn₁ x₁) :
    CoupPure (fun a b => a.1 = b.1 ∧ MPrimMidEqAt ℓ Pt MP R w n qFuel₂ ws honestIn₂ a.1 a.2 b.2)
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimStage1 ℓ Pt R w ws X_B x₁ qFuel₁))
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimStage1 ℓ Pt R w ws Y_B x₁ qFuel₁)) := by
  have hKindLt : ∀ t : KeyIndQuery S, ws.game.kind t < 2 := fun t => by rw [hKind]; exact (keyIndQueryKind t).isLt
  unfold mprimStage1; rw [simulateQ_bind, simulateQ_bind]
  refine CoupPure.bind (CoupPure.refl_mem _) fun ⟨_, snap₀⟩ _ ⟨hEq0, hMem0⟩ => ?_; cases hEq0
  have hLoop0 := hHonChain x₁ hx₁ _ (support_embedPrimOnly_restrictHonest hP hSpqr _ hMem0)
  have hDone : ∀ (b : Bool) (snap : RAMSnapshot R.r),
      let step := simulateQ (embedPrimOnly ℓ Pt) (evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap (ws.cAOut.encode b))
      CoupPure (fun a c => a.1 = c.1 ∧ MPrimMidEqAt ℓ Pt MP R w n qFuel₂ ws honestIn₂ a.1 a.2 c.2)
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (step >>= fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)))
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (step >>= fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2))) := fun b snap => by
    dsimp only; simp only [simulateQ_bind]
    refine CoupPure.bind (CoupPure.refl _) fun _ _ h => ?_; cases h; simp only [simulateQ_pure]; exact CoupPure.pure ⟨rfl, rfl, rfl⟩
  suffices hLoop : ∀ (oa₁ oa₂ : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r), fuel ≤ qFuel₂ →
      eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) oa₁ oa₂ →
      AdvGameBounded ws.game fuel rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa₂) →
      RAMStage1LoopHonestResp ws R w RAMMacros.none 2 qFuel₂ n honestIn₂ PrimAnsHonest PrimAnsHonest chOK fuel rem snap →
      CoupPure (fun a b => a.1 = b.1 ∧ MPrimMidEqAt ℓ Pt MP R w n qFuel₂ ws honestIn₂ a.1 a.2 b.2)
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimCoinStage1Loop ℓ Pt w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa₁ fuel snap))
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimCoinStage1Loop ℓ Pt w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa₂ fuel snap)) from
    hLoop X_B Y_B qFuel₁ counts snap₀ hFuelLe hEqB hBnd hLoop0
  intro oa₁; induction oa₁ with
  | pure b => intro _ _ _ snap _ hEq _ _; have hEq' := eqOnAnsAt_pure_left hEq; subst hEq'; exact hDone b snap
  | queryBind q k₁ ih =>
    intro oa₂ fuel rem snap hfl hEq hB hHR; rcases q with u | (mpq | kq)
    · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      change CoupPure _ (simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) : OracleComp _ _) >>= _))
        (simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) : OracleComp _ _) >>= _))
      rw [simulateQ_bind, simulateQ_bind, simulateQ_oq]
      exact CoupPure.bind (CoupPure.refl _) fun v _ h => by subst h; exact ih v (k₂ v) fuel rem snap hfl (hk v) (advGameBounded_step_inl hB v) hHR
    · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      change CoupPure _ (simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq) : OracleComp _ _) >>= _))
        (simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq) : OracleComp _ _) >>= _))
      rw [simulateQ_bind, simulateQ_bind, simulateQ_oq]; dsimp only [restrictHonest]; rw [bind_map_left, bind_map_left]
      exact CoupPure.bind (CoupPure.refl _) fun s _ h => by
        subst h; exact ih s.1 (k₂ s.1) fuel rem snap hfl
          (hk s.1 ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq s.1).2 (mprimAnsHonest_shortAnsAt mpq s.1 s.2)))
          (advGameBounded_step_mprimAnsHonest hB s.2) hHR
    · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      cases fuel with
      | zero => exact hDone ws.cAOut.defaultVal snap
      | succ fuel' =>
        obtain ⟨_, hkPos, hFitQ, hBNext⟩ := advGameBounded_step_game hKindLt hB
        let kIdx : Fin 2 := ⟨ws.game.kind kq, hKindLt kq⟩
        change CoupPure _ (simulateQ _ (simulateQ (embedPrimOnly ℓ Pt) _ >>= _)) (simulateQ _ (simulateQ (embedPrimOnly ℓ Pt) _ >>= _))
        rw [simulateQ_bind, simulateQ_bind]
        refine CoupPure.bind (CoupPure.refl_mem _) fun ⟨outBits, snap'⟩ _ ⟨hEqP, hMemP⟩ => ?_; cases hEqP
        have hBranch := hHR.2 kq kIdx rfl hkPos (by rwa [hGameEnc]) _ (support_embedPrimOnly_restrictHonest hP hSpqr _ hMemP)
        rcases outBits with _ | ⟨hd, tl⟩
        · exact False.elim hBranch
        · cases hd
          · obtain ⟨hCanR, hLenR, hHR'⟩ := hBranch
            exact ih _ _ fuel' _ snap' (by omega) (hk _ (by rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff, ← hCanR]; exact hLenR)) (hBNext _) hHR'
          · obtain ⟨_, hPausedHR⟩ := hBranch; simp only [simulateQ_pure]
            exact CoupPure.pure ⟨rfl, rfl, Function.update rem kIdx (rem kIdx - 1), rfl, hPausedHR, fun resp =>
              ⟨⟨(hBNext resp).1.mono (by omega), (hBNext resp).2.1, (hBNext resp).2.2⟩, fun hShort => hk resp hShort⟩⟩

theorem mprimStage2_honest_congr_adv (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ιT : Type} {T : OracleSpec ιT} {In₁ Ch In₂ Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R : TwoStageRAMTransducer) (w n qFuel₂ : ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (hGameEnc : ws.game.encQ = BitCodec.encode) (hKind : ws.game.kind = fun t => (keyIndQueryKind t).val)
    {honestIn₂ : Ch → In₂ → Prop} {ch : Ch}
    {mid₁ mid₂ : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r}
    (hMid : MPrimMidEqAt ℓ Pt MP R w n qFuel₂ ws honestIn₂ ch mid₁ mid₂) {x₂ : In₂} (hx₂ : honestIn₂ ch x₂) :
    simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimStage2 ℓ Pt R w ws mid₁ x₂ qFuel₂) =
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimStage2 ℓ Pt R w ws mid₂ x₂ qFuel₂) := by
  have hKindLt : ∀ t : KeyIndQuery S, ws.game.kind t < 2 := fun t => by rw [hKind]; exact (keyIndQueryKind t).isLt
  rcases mid₁ with ⟨b₁, s₁⟩ | ⟨t₁ | kq₁, s₁, cont₁⟩ <;> rcases mid₂ with ⟨b₂, s₂⟩ | ⟨t₂ | kq₂, s₂, cont₂⟩ <;> try exact False.elim hMid
  · obtain ⟨rfl, rfl⟩ := hMid; rfl
  · obtain ⟨rfl, rem, rfl, hPausedHR, hCont⟩ := hMid
    dsimp only [mprimStage2]; simp only [simulateQ_bind]
    refine bind_congr_of_forall_mem_support _ fun ⟨respBits, snap₁⟩ hMem1 => ?_
    obtain ⟨hCan0, hLen0, hPostHR⟩ := hPausedHR x₂ hx₂ _ (support_embedPrimOnly_restrictHonest hP hSpqr _ hMem1)
    obtain ⟨hB0, hEq0⟩ := hCont (ws.game.decR kq₁ respBits)
    have hEq0' := hEq0 (by rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff, ← hCan0]; exact hLen0)
    suffices hLoop : ∀ (oa₁ oa₂ : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
        (fuel : ℕ) (rem' : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
        eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) oa₁ oa₂ →
        AdvGameBounded ws.game fuel rem' n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa₂) →
        RAMStage2PostLoopHonestResp ws R w RAMMacros.none 2 n PrimAnsHonest fuel rem' snap →
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimCoinHandleLoop ℓ Pt w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut oa₁ fuel snap) =
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimCoinHandleLoop ℓ Pt w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut oa₂ fuel snap) by
      rw [hLoop _ _ qFuel₂ rem snap₁ hEq0' hB0 hPostHR]
    intro oa₁; induction oa₁ with
    | pure _ => intro _ _ _ _ hEq _ _; have hEq' := eqOnAnsAt_pure_left hEq; subst hEq'; rfl
    | queryBind q k₁ ih =>
      intro oa₂ fuel rem' snap hEq hB hHR; rcases q with u | (mpq | kq)
      · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
        change simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) : OracleComp _ _) >>= _) =
          simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) : OracleComp _ _) >>= _)
        rw [simulateQ_bind, simulateQ_bind]; exact bind_congr fun v => ih v (k₂ v) fuel rem' snap (hk v) (advGameBounded_step_inl hB v) hHR
      · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
        change simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq) : OracleComp _ _) >>= _) =
          simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq) : OracleComp _ _) >>= _)
        rw [simulateQ_bind, simulateQ_bind, simulateQ_oq]; dsimp only [restrictHonest]; rw [bind_map_left, bind_map_left]
        exact bind_congr fun s => ih s.1 (k₂ s.1) fuel rem' snap
          (hk s.1 ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq s.1).2 (mprimAnsHonest_shortAnsAt mpq s.1 s.2)))
          (advGameBounded_step_mprimAnsHonest hB s.2) hHR
      · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
        cases fuel with
        | zero => rfl
        | succ fuel' =>
          obtain ⟨_, hkPos, hFitQ, hBNext⟩ := advGameBounded_step_game hKindLt hB
          change simulateQ _ (simulateQ (embedPrimOnly ℓ Pt) _ >>= _) = simulateQ _ (simulateQ (embedPrimOnly ℓ Pt) _ >>= _)
          rw [simulateQ_bind, simulateQ_bind]
          refine bind_congr_of_forall_mem_support _ fun ⟨respBits, snap'⟩ hMem => ?_
          obtain ⟨hCanR, hLenR, hHR'⟩ := hHR kq ⟨ws.game.kind kq, hKindLt kq⟩ rfl hkPos (by rwa [hGameEnc]) _ (support_embedPrimOnly_restrictHonest hP hSpqr _ hMem)
          exact ih _ _ fuel' _ snap' (hk _ (by rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff, ← hCanR]; exact hLenR)) (hBNext _) hHR'

/-! ## §5. End-to-End Game-Advantage Bridges (`GapSigEufCma`, `GapDhWithSign`, `KemShCr`) -/

theorem shcrKeyPair_honest_and_fit {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk sk : Bytes} (hks : (pk, sk) ∈ support (sampleKemKeyGen P)) :
    ShcrIn₁Honest (pk, sk) ∧ (BitCodec.encode (pk, sk)).length ≤ ramWireMin := by
  simp only [sampleKemKeyGen, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hks
  obtain ⟨seed, -, hEq⟩ := hks; have hk := hP.kemKeyGen_valid seed
  have hp : pk = (P.kemKeyGen seed).1 := congrArg Prod.fst hEq
  have hs : sk = (P.kemKeyGen seed).2 := congrArg Prod.snd hEq
  subst hp; subst hs
  refine ⟨⟨by dsimp only [ShcrIn₁Honest, kyberPkLen] at hk ⊢; omega, by dsimp only [ShcrIn₁Honest] at hk ⊢; omega⟩, ?_⟩
  rw [encode_prod_len]; dsimp only; rw [encode_bytes_len, encode_bytes_len, hk.1, hk.2]; unfold ramWireMin kyberPkLen; decide

theorem shcrEncaps_honest_and_fit {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk' r ss ct : Bytes} (hEnc : P.kemEncaps pk' r = some (ss, ct)) :
    ShcrIn₂Honest pk' (ss, ct) ∧ (BitCodec.encode (ss, ct)).length ≤ ramWireMin := by
  obtain ⟨hss, hct⟩ := hP.kemEncaps_len pk' r ss ct hEnc
  refine ⟨⟨by dsimp only [ShcrIn₂Honest] at hss ⊢; omega, by dsimp only [ShcrIn₂Honest, kyberCtLen] at hct ⊢; omega⟩, ?_⟩
  rw [encode_prod_len]; dsimp only; rw [encode_bytes_len, encode_bytes_len, hss, hct]; unfold ramWireMin; decide

/-- **End-to-end `GapSigEufCma` advantage bridge for `KeyIndMPrimTransducerLinksSlack.sig_link`.** -/
theorem gapSig_adv_le_of_mprimEval1 (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {D_ki : ℕ} {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {b : QueryBudget} {w n q_sig q_ddh q_prim : ℕ}
    (B : BoundedAdv (KeyIndAdversary S) b) (hFitB : MainSecurity.AllQueriesFit n B.1.run)
    {X_B g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hEqB : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) X_B g_B)
    (hSimB : B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B)
    {R_sig : OracleRAMTransducer}
    (hRed : RAMRedForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds ![q_sig, q_ddh, q_prim]
      (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b))
    {g_nat : Bytes → OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (Bytes × Bytes)}
    {sigNat : GapSigEufCmaAdv}
    (hRunNat : ∀ pk : Bytes, (BitCodec.encode pk).length ≤ ramWireMin →
      sigNat.run pk = simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) (g_nat pk))
    (hObs : ∀ pk : Bytes, SigInHonest pk → (BitCodec.encode pk).length ≤ ramWireMin →
      simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (g_nat pk) =
        simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
          (mprimEval1 ℓ Pt R_sig w (sigWire (keyIndGame S)) X_B pk b.q_total)) :
    GapSigEufCma MP.P MP.P.isValidDhTriple
        (sigAdvOf w R_sig (keyIndGame S) B.1.run b.q_total q_sig q_ddh q_prim) ≤
      GapSigEufCma MP.P MP.P.isValidDhTriple sigNat := by
  have hAdvBnd := keyIndBoundedAdv_advGameBounded B hFitB
  have hAdvBndG : AdvGameBounded (sigWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by rw [← hSimB]; exact hAdvBnd
  suffices hExp : gapSigEufCmaExp MP.P MP.P.isValidDhTriple (sigAdvOf w R_sig (keyIndGame S) B.1.run b.q_total q_sig q_ddh q_prim) =
    gapSigEufCmaExp MP.P MP.P.isValidDhTriple sigNat by unfold GapSigEufCma; rw [hExp]
  unfold gapSigEufCmaExp; refine bind_congr_of_forall_mem_support _ fun sk _ => ?_
  set pk := MP.P.sigPkGen sk; obtain ⟨hHonPk, hFitPk⟩ := sigPkGen_honest_and_fit hP sk
  set sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) ProbComp) := fun (.sign m) => do
    let r ← liftM sampleRandom64; let sig := MP.P.sigSign sk m r; modify (m :: ·); return sig
  set ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) ProbComp) := fun (X, Y, Z) => pure (MP.P.isValidDhTriple X Y Z)
  let chalS : QueryImpl sigAndDdhSpec (StateT (List Bytes) ProbComp) := sigImpl + ddhImpl
  let chalOrig : QueryImpl (primSpec + sigAndDdhSpec) (StateT (List Bytes) ProbComp) :=
    (fun q₁ => ((primBaseImpl MP.P).liftTarget (StateT (List Bytes) ProbComp)) (.inr q₁)) + chalS
  let mpLift : QueryImpl (MPrimGA ℓ Pt) (StateT (List Bytes) ProbComp) := (mprimProbImpl ℓ Pt MP).liftTarget (StateT (List Bytes) ProbComp)
  have hSigDdh : ∀ (s : List Bytes) (cq : sigAndDdhSpec.Domain) out, out ∈ support ((chalS cq).run s) →
      SigDdhAnsHonest (.inr cq) out.1 ∧ ShortAnsAt sigAndDdhSpec sigAndDdhAnsBudget cq out.1 := fun s cq out hout => by
    have hB : sigAndDdhAnsBudget = ansBudgetSum (W₁ := sigOracleSpec) (W₂ := gapDhOracleSpec) (fun _ => 2 ^ 17) (fun _ => 2 ^ 17) := by
      funext x; rcases x with _ | _ <;> rfl
    rcases cq with sq | ⟨X, Y, Z⟩
    · cases sq with | sign m =>
      change out ∈ support ((sigImpl (.sign m)).run s) at hout; dsimp only [sigImpl] at hout
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨⟨r, _⟩, -, rfl, -⟩ := hout; have hSL := sigSign_byte_len hP sk m r
      refine ⟨hSL, ?_⟩; rw [hB, shortAnsAt_sum_inl_iff]; unfold ShortAnsAt
      change (BitCodec.encode (SigQuery.sign m) ++ BitCodec.encode (MP.P.sigSign sk m r)).length ≤ (BitCodec.encode (SigQuery.sign m)).length + 2 ^ 17
      rw [List.length_append, encode_bytes_len, hSL]; exact Nat.add_le_add_left (by decide) _
    · change out ∈ support ((ddhImpl (X, Y, Z)).run s) at hout; dsimp only [ddhImpl] at hout
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout
      refine ⟨trivial, ?_⟩; rw [hB, shortAnsAt_sum_inr_iff]; unfold ShortAnsAt
      change (BitCodec.encode (X, Y, Z) ++ BitCodec.encode (MP.P.isValidDhTriple X Y Z)).length ≤ (BitCodec.encode (X, Y, Z)).length + 2 ^ 17
      rw [List.length_append, encode_bool_len]; exact Nat.add_le_add_left (by decide) _
  have hHonOrig : ∀ s : List Bytes, True → ∀ (q : (primSpec + sigAndDdhSpec).Domain) out, out ∈ support ((chalOrig q).run s) →
      ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q out.1 ∧ True := fun s _ q out hout => ⟨by
    rcases q with q₁ | cq
    · exact (shortAnsAt_sum_inl_iff primSpec sigAndDdhSpec _ _ q₁ out.1).2 (primImpl_shortAnsAt hP hSpqr q₁ out.1 (primBaseImpl_liftTarget_inr_mem hout).1)
    · exact (shortAnsAt_sum_inr_iff primSpec sigAndDdhSpec _ _ cq out.1).2 (hSigDdh s cq out hout).2, trivial⟩
  have hHonMP : ∀ s : List Bytes, True → ∀ (q : (MPrimGA ℓ Pt + sigAndDdhSpec).Domain) out, out ∈ support (((mpLift + chalS) q).run s) →
      MPrimSigDdhHonest ℓ Pt MP q out.1 ∧ True := fun s _ q out hout => ⟨by
    rcases q with mpq | cq
    · change out ∈ support ((StateT.lift (mprimProbImpl ℓ Pt MP mpq)).run s) at hout
      simp only [StateT.run_lift, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨a, ha, rfl⟩ := hout; exact mprimAnsHonest_of_mprimProbImpl hPt hP hSpqr mpq a ha
    · exact hSigDdh s cq out hout, trivial⟩
  have hHonTot := (hObs pk hHonPk hFitPk).trans
    (mprimEval1_honest_congr_adv ℓ Pt MP hP hSpqr R_sig w n b.q_total (keyIndKindCounts b) (sigWire (keyIndGame S)) rfl rfl hRed.res.honestResp hEqB hAdvBndG hHonPk)
  have hRunEq : (simulateQ (((primBaseImpl MP.P).liftTarget (StateT (List Bytes) ProbComp)) + chalS)
        ((sigAdvOf w R_sig (keyIndGame S) B.1.run b.q_total q_sig q_ddh q_prim).run pk)).run [] =
      (simulateQ (((primBaseImpl MP.P).liftTarget (StateT (List Bytes) ProbComp)) + chalS) (sigNat.run pk)).run [] := by
    rw [hRunNat pk hFitPk]; dsimp only [sigAdvOf, OracleRAMTransducer.eval]
    rw [show (sigWire (keyIndGame S)).bridge.toQueryImpl = routeUnifAssoc primSpec sigAndDdhSpec from unifAssocBridge_toQueryImpl _ _]
    unfold capQ₀; rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split]
    rw [simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run MP.P) hHonOrig _ (fun j => by
      have hQ0 := hRed.res.queryCaps pk hHonPk (by dsimp [sigWire, keyIndNIO]; exact le_trans hFitPk (by unfold ramWireMin; omega)) B.1.run hAdvBnd B.2 j
      rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
      exact isQueryBoundP_mono_pred _ (fun t ht => by
        fin_cases j <;> (rcases t with _ | (_ | (_ | _)) <;> simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, sigChalPreds] at ht ⊢)) hQ0) [] trivial]
    rw [← simulateQ_routeUnifAssoc_split]; conv_lhs => rw [hSimB]
    rw [← simulateQ_stateful_routeMPrimToSigDdh_mprimEval1 ℓ Pt MP chalS R_sig w (sigWire (keyIndGame S)) g_B pk b.q_total [],
        simulateQ_stateful_routeMPrimToSigDdh ℓ Pt MP chalS _ [], simulateQ_stateful_routeMPrimToSigDdh ℓ Pt MP chalS (g_nat pk) []]
    exact simulateQ_stateful_eq_of_honest (primBaseImpl_liftTarget_inl_run MP.P) hHonMP hHonTot.symm [] trivial
  exact congrArg (· >>= _) hRunEq

/-- **End-to-end `GapDhWithSign` advantage bridge for `KeyIndMPrimTransducerLinksSlack.gdh_link`.** -/
theorem gapDh_adv_le_of_mprimEval1 (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {D_ki : ℕ} {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {b : QueryBudget} {w n q_ddh q_sig q_prim : ℕ}
    (B : BoundedAdv (KeyIndAdversary S) b) (hFitB : MainSecurity.AllQueriesFit n B.1.run)
    {X_B g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hEqB : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) X_B g_B)
    (hSimB : B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B)
    {R_gdh : OracleRAMTransducer}
    (hRed : RAMRedForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds ![q_ddh, q_sig, q_prim]
      (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b))
    {g_nat : (Bytes × Bytes) → OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) Bytes}
    {gdhNat : GapDhWithSignAdv}
    (hRunNat : ∀ U V : Bytes, (BitCodec.encode (U, V)).length ≤ ramWireMin →
      gdhNat.run U V = simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) (g_nat (U, V)))
    (hObs : ∀ uv : Bytes × Bytes, GdhInHonest uv → (BitCodec.encode uv).length ≤ ramWireMin →
      simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (g_nat uv) =
        simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
          (mprimEval1 ℓ Pt R_gdh w (gdhWire (keyIndGame S)) X_B uv b.q_total)) :
    GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8
        (gdhAdvOf w R_gdh (keyIndGame S) B.1.run b.q_total q_ddh q_sig q_prim) ≤
      GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8 gdhNat := by
  have hAdvBnd := keyIndBoundedAdv_advGameBounded B hFitB
  have hAdvBndG : AdvGameBounded (gdhWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by rw [← hSimB]; exact hAdvBnd
  suffices hExp : gapDhWithSignExp MP.P MP.P.isValidDhTriple MP.P.pow8 (gdhAdvOf w R_gdh (keyIndGame S) B.1.run b.q_total q_ddh q_sig q_prim) =
    gapDhWithSignExp MP.P MP.P.isValidDhTriple MP.P.pow8 gdhNat by unfold GapDhWithSign; rw [hExp]
  unfold gapDhWithSignExp
  refine bind_congr_of_forall_mem_support _ fun u _ => bind_congr_of_forall_mem_support _ fun v _ => ?_
  set U := MP.P.x25519Base u; set V := MP.P.x25519Base v; obtain ⟨hHonUV, hFitUV⟩ := x25519Base_pair_honest_and_fit hP u v
  set sigImpl : QueryImpl sigOracleSpec ProbComp := fun (.sign m) => do let r ← sampleRandom64; return MP.P.sigSign u m r
  set ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (MP.P.isValidDhTriple X Y Z)
  let chalImpl : QueryImpl sigAndDdhSpec ProbComp := sigImpl + ddhImpl
  have hHonOrig := answersFitAt_sum (primImpl_shortAnsAt hP hSpqr) (sigAndDdh_stateless_shortAnsAt hP u MP.P.isValidDhTriple)
  have hHonMP : ∀ (q : (MPrimGA ℓ Pt + sigAndDdhSpec).Domain) a, a ∈ support ((mprimProbImpl ℓ Pt MP + chalImpl) q) →
      MPrimSigDdhHonest ℓ Pt MP q a := fun q a ha => by
    rcases q with mpq | (sq | dq)
    · exact mprimAnsHonest_of_mprimProbImpl hPt hP hSpqr mpq a ha
    · cases sq with | sign m =>
      have hShort := sigAndDdh_stateless_shortAnsAt hP u MP.P.isValidDhTriple (.inl (.sign m)) a (by change a ∈ support (chalImpl (.inl (.sign m))) at ha; exact ha)
      simp only [QueryImpl.add_apply_inr, chalImpl, QueryImpl.add_apply_inl, sigImpl, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at ha
      obtain ⟨r, -, rfl⟩ := ha; exact ⟨sigSign_byte_len hP u m r, hShort⟩
    · exact ⟨trivial, sigAndDdh_stateless_shortAnsAt hP u MP.P.isValidDhTriple (.inr dq) a (by change a ∈ support (chalImpl (.inr dq)) at ha; exact ha)⟩
  have hHonTot := (hObs (U, V) hHonUV hFitUV).trans
    (mprimEval1_honest_congr_adv ℓ Pt MP hP hSpqr R_gdh w n b.q_total (keyIndKindCounts b) (gdhWire (keyIndGame S)) rfl rfl hRed.res.honestResp hEqB hAdvBndG hHonUV)
  have hSplitEq : ((fun u0 => primBaseImpl MP.P (.inl u0)) + ((fun q₁ => primBaseImpl MP.P (.inr q₁)) + chalImpl)) =
      (QueryImpl.ofLift unifSpec ProbComp + (primImpl MP.P + chalImpl)) := rfl
  have hRunEq : simulateQ (primBaseImpl MP.P + chalImpl) ((gdhAdvOf w R_gdh (keyIndGame S) B.1.run b.q_total q_ddh q_sig q_prim).run U V) =
      simulateQ (primBaseImpl MP.P + chalImpl) (gdhNat.run U V) := by
    rw [hRunNat U V hFitUV]; dsimp only [gdhAdvOf, OracleRAMTransducer.eval]
    rw [show (gdhWire (keyIndGame S)).bridge.toQueryImpl = routeUnifAssoc primSpec sigAndDdhSpec from unifAssocBridge_toQueryImpl _ _]
    unfold capQ₀; rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, hSplitEq]
    rw [simulateQ_capQ_eq_of_restrictAnsAt _ _ _ hHonOrig _ fun j => by
      have hQ0 := hRed.res.queryCaps (U, V) hHonUV (by dsimp [gdhWire, keyIndNIO]; exact le_trans hFitUV (by unfold ramWireMin; omega)) B.1.run hAdvBnd B.2 j
      rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
      exact isQueryBoundP_mono_pred _ (fun t ht => by
        fin_cases j <;> (rcases t with _ | (_ | (_ | _)) <;> simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, gdhChalPreds] at ht ⊢)) hQ0]
    rw [← hSplitEq, ← simulateQ_routeUnifAssoc_split]; conv_lhs => rw [hSimB]
    rw [← simulateQ_stateless_routeMPrimToSigDdh_mprimEval1 ℓ Pt MP chalImpl R_gdh w (gdhWire (keyIndGame S)) g_B (U, V) b.q_total,
        simulateQ_stateless_routeMPrimToSigDdh ℓ Pt MP chalImpl _, simulateQ_stateless_routeMPrimToSigDdh ℓ Pt MP chalImpl (g_nat (U, V))]
    exact simulateQ_stateless_eq_of_honest (mprimProbImpl ℓ Pt MP + chalImpl) hHonMP hHonTot.symm
  exact congrArg (· >>= _) hRunEq

/-- **End-to-end `KemShCr` advantage bridge for `KeyIndMPrimTransducerLinksSlack.shcr_link`.** -/
theorem kemShCr_adv_le_of_mprimStage12 (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {D_ki : ℕ} {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {b : QueryBudget} {w n q_prim : ℕ}
    (B : BoundedAdv (KeyIndAdversary S) b) (hFitB : MainSecurity.AllQueriesFit n B.1.run)
    {X_B g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hEqB : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) X_B g_B)
    (hSimB : B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B)
    {R_shcr : TwoStageRAMTransducer}
    (hRed : RAMRed2ForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      ShcrIn₁Honest ShcrIn₂Honest q_prim (shcrWire (keyIndGame S)) R_shcr (fun _ => True) (KeyIndAdvOK S b))
    {shcrNat : KemShCrAdv}
    {chooseW : (Bytes × Bytes) → OracleComp (unifSpec + MPrimGA ℓ Pt) (Bytes × shcrNat.State)}
    {findW : shcrNat.State → (Bytes × Bytes) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bytes}
    (hChooseEq : ∀ pk sk : Bytes, (BitCodec.encode (pk, sk)).length ≤ ramWireMin →
      shcrNat.choosePk pk sk = (fun cs => (cs.1, cs.2)) <$> simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (chooseW (pk, sk)))
    (hFindEq : ∀ (st : shcrNat.State) (ss ct : Bytes), (BitCodec.encode (ss, ct)).length ≤ ramWireMin →
      shcrNat.findCollision st ss ct = simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (findW st (ss, ct)))
    (RelMach : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R_shcr.r → shcrNat.State → Prop)
    (hStage1Mach : ∀ ps : Bytes × Bytes, ShcrIn₁Honest ps → (BitCodec.encode ps).length ≤ ramWireMin →
      CoupPure (fun x y => x.1 = y.1 ∧ RelMach x.2 y.2)
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimStage1 ℓ Pt R_shcr w (shcrWire (keyIndGame S)) X_B ps b.q_total))
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (chooseW ps)))
    (hStage2Mach : ∀ (ps : Bytes × Bytes) (pk' : Bytes)
      (mid : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R_shcr.r) (st : shcrNat.State) (sc : Bytes × Bytes),
      ShcrIn₁Honest ps → (BitCodec.encode ps).length ≤ ramWireMin →
      ShcrIn₂Honest pk' sc → (BitCodec.encode sc).length ≤ ramWireMin → RelMach mid st →
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimStage2 ℓ Pt R_shcr w (shcrWire (keyIndGame S)) mid sc b.q_total) =
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (findW st sc)) :
    KemShCr MP.P (shcrAdvOf w R_shcr (keyIndGame S) B.1.run b.q_total q_prim) ≤ KemShCr MP.P shcrNat := by
  have hAdvBnd := keyIndBoundedAdv_advGameBounded B hFitB
  have hAdvBndG : AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by rw [← hSimB]; exact hAdvBnd
  let shcr0 := shcrAdvOf w R_shcr (keyIndGame S) B.1.run b.q_total q_prim
  let shcrUncap : KemShCrAdv :=
    { State := RAMTransducerMid (keyIndSpec S) Bool R_shcr.r
      choosePk := fun pk sk => R_shcr.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => B.1.run) (pk, sk) b.q_total
      findCollision := fun mid ss ct => R_shcr.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid (ss, ct) b.q_total
      q_prim := q_prim }
  have hBaseEq : primBaseImpl MP.P = QueryImpl.ofLift unifSpec ProbComp + primImpl MP.P := rfl
  have hStripCap : ∀ {α : Type} (ps : Fin 1 → (unifSpec + primSpec).Domain → Bool)
      (Z : OracleComp (unifSpec + primSpec) α),
      (∀ t, ps 0 t = isPrimQuery₀ t) →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) Z) (fun t => isPrimQuery₀ t = true) q_prim →
      simulateQ (primBaseImpl MP.P) (capQ₀ ps ![q_prim] Z) = simulateQ (primBaseImpl MP.P) Z := fun ps Z hps hQ => by
    unfold capQ₀; rw [hBaseEq, simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (primImpl_shortAnsAt hP hSpqr) _ fun j => by
      fin_cases j; exact isQueryBoundP_mono_pred _ (fun t ht => by simpa [hps] using ht) hQ]
  have hEqUncap : KemShCr MP.P shcr0 = KemShCr MP.P shcrUncap := by
    refine kemShCr_eq_of_primBaseImpl_coup MP.P shcr0 shcrUncap (fun _ m₁ m₂ => m₁ = m₂) ?_ ?_
    · intro pk sk hks; obtain ⟨_, hFitPS⟩ := shcrKeyPair_honest_and_fit hP hks
      have hQAll := hRed.res.queryCaps (pk, sk) (([] : Bytes), ([] : Bytes))
        (by dsimp [shcrWire, keyIndNIO]; exact le_trans hFitPS (by unfold ramWireMin; omega))
        (by have hLen : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length = 2 := by decide
            change (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ keyIndNIO n
            rw [hLen]; dsimp [keyIndNIO]; omega)
        B.1.run hAdvBnd B.2
      rw [pqPrimAnsBudget_eq_primAnsBudget, simulateQ_bind] at hQAll
      dsimp only [shcr0, shcrAdvOf, TwoStageRAMTransducer.eval1]
      rw [show (shcrWire (keyIndGame S)).bridge₁ = MainSecurity.unifBridge primSpec from rfl, simulateQ_unifBridge_toQueryImpl,
          hStripCap _ _ (fun _ => by simp) (isQueryBoundP_mono_pred _ (fun t ht => by cases t <;> simp [isPrimQuery₀] at ht ⊢) (isQueryBoundP_of_bind_left _ _ _ hQAll))]
      let ⟨J, hJ1, hJ2, hJ3⟩ := CoupPure.refl (simulateQ (primBaseImpl MP.P) (shcrUncap.choosePk pk sk))
      exact ⟨J, hJ1, hJ2, fun p hp => by have h := hJ3 p hp; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    · intro pk sk pk' st₁ st₂ _ ss ct hks hMem₂ hStEq _ hEnc; subst hStEq
      obtain ⟨_, hFitPS⟩ := shcrKeyPair_honest_and_fit hP hks; obtain ⟨_, hFitSC⟩ := shcrEncaps_honest_and_fit hP hEnc
      have hQAll := hRed.res.queryCaps (pk, sk) (ss, ct)
        (by dsimp [shcrWire, keyIndNIO]; exact le_trans hFitPS (by unfold ramWireMin; omega))
        (by dsimp [shcrWire, keyIndNIO]; exact le_trans hFitSC (by unfold ramWireMin; omega)) B.1.run hAdvBnd B.2
      rw [pqPrimAnsBudget_eq_primAnsBudget, simulateQ_bind] at hQAll
      have hMemAns : (pk', st₁) ∈ MainSecurity.supportAnsAt (spec := primSpec) primAnsBudget
          (R_shcr.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => B.1.run) (pk, sk) b.q_total) := by
        rw [hBaseEq, ← simulateQ_evalHonestProb_restrictHonest (primImpl MP.P) (primImpl_shortAnsAt hP hSpqr)] at hMem₂
        have hSub := support_simulateQ_subset (evalHonestProb (primImpl MP.P) (primImpl_shortAnsAt hP hSpqr)) _ hMem₂
        rwa [show restrictHonest (ShortAnsAt primSpec primAnsBudget) = restrictAnsAt (spec := primSpec) primAnsBudget by funext t; cases t <;> rfl] at hSub
      have hQ2 := isQueryBoundP_of_bind_right_mem_support
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (R_shcr.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => B.1.run) (pk, sk) b.q_total))
        (fun p => simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (R_shcr.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) p.2 (ss, ct) b.q_total)) _ hMemAns hQAll
      dsimp only [shcr0, shcrAdvOf, TwoStageRAMTransducer.eval2]
      rw [show (shcrWire (keyIndGame S)).bridge₂ = MainSecurity.unifBridge primSpec from rfl, simulateQ_unifBridge_toQueryImpl,
          hStripCap _ _ (fun _ => by simp) (isQueryBoundP_mono_pred _ (fun t ht => by cases t <;> simp [isPrimQuery₀] at ht ⊢) hQ2)]
  let shcrMP_g : KemShCrAdv :=
    { State := RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R_shcr.r
      choosePk := fun pk sk => simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (mprimStage1 ℓ Pt R_shcr w (shcrWire (keyIndGame S)) g_B (pk, sk) b.q_total)
      findCollision := fun mid ss ct => simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (mprimStage2 ℓ Pt R_shcr w (shcrWire (keyIndGame S)) mid (ss, ct) b.q_total)
      q_prim := q_prim }
  let shcrMP_X : KemShCrAdv :=
    { State := Bytes × RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R_shcr.r
      choosePk := fun pk sk => (fun cs => (cs.1, (cs.1, cs.2))) <$> simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (mprimStage1 ℓ Pt R_shcr w (shcrWire (keyIndGame S)) X_B (pk, sk) b.q_total)
      findCollision := fun st ss ct => simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (mprimStage2 ℓ Pt R_shcr w (shcrWire (keyIndGame S)) st.2 (ss, ct) b.q_total)
      q_prim := q_prim }
  have hEq1 : KemShCr MP.P shcrUncap = KemShCr MP.P shcrMP_g :=
    kemShCr_eq_of_primBaseImpl_coup MP.P shcrUncap shcrMP_g (fun _ => MPrimMidRel ℓ Pt MP)
      (fun pk sk _ => by dsimp only [shcrUncap, shcrMP_g]; rw [hSimB, simulateQ_primBaseImpl_routeMPrimToPrimBase]; exact coupPure_simMPrimCoin_mprimStage1 ℓ Pt MP R_shcr w (shcrWire (keyIndGame S)) g_B (pk, sk) b.q_total)
      (fun _ _ _ _ _ _ ss ct _ _ hRel _ _ => by dsimp only [shcrUncap, shcrMP_g]; rw [simulateQ_primBaseImpl_routeMPrimToPrimBase]; exact simulateQ_simMPrimCoin_mprimStage2 ℓ Pt MP R_shcr w (shcrWire (keyIndGame S)) hRel (ss, ct) b.q_total)
  have hEq2 : KemShCr MP.P shcrMP_X = KemShCr MP.P shcrMP_g :=
    kemShCr_eq_of_primBaseImpl_coup MP.P shcrMP_X shcrMP_g
      (fun _ st₁ mid₂ => MPrimMidEqAt ℓ Pt MP R_shcr w n b.q_total (shcrWire (keyIndGame S)) ShcrIn₂Honest st₁.1 st₁.2 mid₂)
      (fun pk sk hks => by
        obtain ⟨hHonPS, _⟩ := shcrKeyPair_honest_and_fit hP hks
        dsimp only [shcrMP_X, shcrMP_g]; rw [simulateQ_map, simulateQ_primBaseImpl_routeMPrimToPrimBase, simulateQ_primBaseImpl_routeMPrimToPrimBase]
        have hC := coupPure_simMPrimCoin_of_honest ℓ Pt hPt MP hP hSpqr (mprimStage1_honest_coup_adv ℓ Pt MP hP hSpqr R_shcr w n b.q_total b.q_total (keyIndKindCounts b) (shcrWire (keyIndGame S)) rfl rfl hRed.res.honestResp le_rfl hEqB hAdvBndG hHonPS)
        simpa only [id_map] using CoupPure.map (fun cs => (cs.1, (cs.1, cs.2))) id hC (fun _ _ h => h))
      (fun _ _ _ st₁ _ _ ss ct _ _ hRel _ hEnc => by
        obtain ⟨hHonSC, _⟩ := shcrEncaps_honest_and_fit hP hEnc
        dsimp only [shcrMP_X, shcrMP_g]; rw [simulateQ_primBaseImpl_routeMPrimToPrimBase, simulateQ_primBaseImpl_routeMPrimToPrimBase]
        exact simulateQ_simMPrimCoin_eq_of_honest ℓ Pt hPt MP hP hSpqr (mprimStage2_honest_congr_adv ℓ Pt MP hP hSpqr R_shcr w n b.q_total (shcrWire (keyIndGame S)) rfl rfl hRel hHonSC))
  have hEq3 : KemShCr MP.P shcrMP_X = KemShCr MP.P shcrNat :=
    kemShCr_eq_of_primBaseImpl_coup MP.P shcrMP_X shcrNat
      (fun _ st₁ st₂ => ∃ pk sk, ShcrIn₁Honest (pk, sk) ∧ (BitCodec.encode (pk, sk)).length ≤ ramWireMin ∧ RelMach st₁.2 st₂)
      (fun pk sk hks => by
        obtain ⟨hHonPS, hFitPS⟩ := shcrKeyPair_honest_and_fit hP hks; dsimp only [shcrMP_X]
        rw [hChooseEq pk sk hFitPS, show (fun cs : Bytes × shcrNat.State => (cs.1, cs.2)) = id by funext ⟨_, _⟩; rfl, id_map, simulateQ_map, simulateQ_primBaseImpl_routeMPrimToPrimBase, simulateQ_primBaseImpl_routeMPrimToPrimBase]
        have hC := coupPure_simMPrimCoin_of_honest ℓ Pt hPt MP hP hSpqr (hStage1Mach (pk, sk) hHonPS hFitPS)
        simpa only [id_map] using CoupPure.map (fun cs => (cs.1, (cs.1, cs.2))) id hC (fun _ _ ⟨h1, h2⟩ => ⟨h1, pk, sk, hHonPS, hFitPS, h2⟩))
      (fun _ _ pk' st₁ st₂ _ ss ct _ _ ⟨pk₀, sk₀, hHonPS, hFitPS, hRelM⟩ _ hEnc => by
        obtain ⟨hHonSC, hFitSC⟩ := shcrEncaps_honest_and_fit hP hEnc; dsimp only [shcrMP_X]
        rw [hFindEq st₂ ss ct hFitSC, simulateQ_primBaseImpl_routeMPrimToPrimBase, simulateQ_primBaseImpl_routeMPrimToPrimBase]
        exact simulateQ_simMPrimCoin_eq_of_honest ℓ Pt hPt MP hP hSpqr (hStage2Mach (pk₀, sk₀) pk' st₁.2 st₂ (ss, ct) hHonPS hFitPS hHonSC hFitSC hRelM))
  rw [hEqUncap, hEq1, ← hEq2, hEq3]

end Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting
