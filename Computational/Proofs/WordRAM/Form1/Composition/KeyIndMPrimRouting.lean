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

Provides `OracleComp` routing, `IsQueryBoundP` transfer, `MPrimAnsHonest` / `MPrimSigDdhHonest`
honest-oracle factorization, lifted 1-stage (`mprimEval1`) and 2-stage (`mprimStage1`,
`mprimStage2`) kernels, and game-advantage bridges (`gapSig_adv_le_of_mprimEval1`,
`gapDh_adv_le_of_mprimEval1`, `kemShCr_adv_le_of_mprimStage12`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec GameWireCodec
  OracleRAMTransducer RAMMacros RAMProgram RAMSnapshot RAMTransducerMid ShortAnsAt
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec WireCodec ansBudgetSum capQ₀
  eqOnAnsAt evalRAMPhase restrictAnsAt routeUnifAssoc runRAMHandleLoop runRAMStage1Loop specAnsAt
  stepFuel supportAnsAt unifBridge)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ GapDhWithSign
  GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KemShCr KemShCrAdv KeyIndAdversary KeyIndQuery
  PrimBaseSpec PrimQuery Primitives QueryBudget Setup SigQuery gapDhOracleSpec gapDhWithSignExp
  gapSigEufCmaExp isDdhChalQuery isPrimQuery isPrimQuery₀ isSigChalQuery kemShCrExp keyIndSpec
  kyberCtLen kyberPkLen primBaseImpl primImpl primSpec sampleKemKeyGen sampleRandom64
  sigAndDdhSpec sigOracleSpec)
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
  pqChalAnsBudget pqPrimAnsBudget sigChalPreds supportHonest)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest)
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
  | query_bind _ _ ih =>
    obtain ⟨a, ha⟩ := ih 0
    exact ⟨a, (mem_support_bind_iff _ _ _).2 ⟨0, by simp, ha⟩⟩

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

/-- Oracle morphism refining `specAnsAt W ansW` to `specHonest W honestW` when `honestW → ShortAnsAt`. -/
@[expose] def restrictAnsToHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansW q a) :
    QueryImpl (unifSpec + specAnsAt W ansW) (OracleComp (unifSpec + specHonest W honestW)) where
  toFun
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

private theorem simulateQ_comp {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {M : Type → Type} [Monad M] [LawfulMonad M]
    (f : QueryImpl spec₁ (OracleComp spec₂)) (g : QueryImpl spec₂ M) (h : QueryImpl spec₁ M)
    (hStep : ∀ q, simulateQ g (f q) = h q) {α : Type} (X : OracleComp spec₁ α) :
    simulateQ g (simulateQ f X) = simulateQ h X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, hStep q, simulateQ_bind, simulateQ_spec_query]
    exact bind_congr ih

private theorem simulateQ_comp_stateT {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {σ : Type} (f : QueryImpl spec₁ (OracleComp spec₂))
    (g : QueryImpl spec₂ (StateT σ ProbComp)) (h : QueryImpl spec₁ (StateT σ ProbComp))
    (hStep : ∀ q s, (simulateQ g (f q)).run s = (h q).run s)
    {α : Type} (X : OracleComp spec₁ α) (s : σ) :
    (simulateQ g (simulateQ f X)).run s = (simulateQ h X).run s :=
  congrFun (simulateQ_comp f g h (fun q => funext (hStep q)) X) s

theorem simulateQ_restrictAnsToHonest_restrictAnsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansW q a)
    {α : Type} (Z : OracleComp (unifSpec + W) α) :
    simulateQ (restrictAnsToHonest hImp) (simulateQ (restrictAnsAt (spec := W) ansW) Z) =
      simulateQ (restrictHonest honestW) Z :=
  simulateQ_comp (restrictAnsAt (spec := W) ansW) (restrictAnsToHonest hImp) (restrictHonest honestW)
    (fun t => by
      rcases t with u | q
      · exact simulateQ_spec_query _ (Sum.inl u)
      · dsimp only [restrictAnsAt, restrictHonest]; rw [simulateQ_map, simulateQ_oq]
        dsimp only [restrictAnsToHonest]; rw [Functor.map_map]) Z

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
  exact ⟨simulateQ impl J, by rw [simulateQ_map], by rw [simulateQ_map],
    fun p hp => hJR p (support_simulateQ_subset impl J hp)⟩

theorem coupPure_restrictHonest_of_ansAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansW q a)
    {α β : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + W) α} {Y : OracleComp (unifSpec + W) β}
    (h : CoupPure Rel (simulateQ (restrictAnsAt (spec := W) ansW) X)
      (simulateQ (restrictAnsAt (spec := W) ansW) Y)) :
    CoupPure Rel (simulateQ (restrictHonest honestW) X) (simulateQ (restrictHonest honestW) Y) := by
  rw [← simulateQ_restrictAnsToHonest_restrictAnsAt hImp X,
      ← simulateQ_restrictAnsToHonest_restrictAnsAt hImp Y]
  exact coupPure_simulateQ (restrictAnsToHonest hImp) h

theorem eqOnAnsAt_mono {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ans₁ ans₂ : W.Domain → ℕ} (hle : ∀ q, ans₁ q ≤ ans₂ q)
    {α : Type} {X Y : OracleComp (unifSpec + W) α}
    (h : eqOnAnsAt (spec := W) ans₂ X Y) : eqOnAnsAt (spec := W) ans₁ X Y := by
  let narrow : QueryImpl (unifSpec + specAnsAt W ans₂) (OracleComp (unifSpec + specAnsAt W ans₁)) :=
    QueryImpl.mk fun
    | .inl u => (OracleSpec.query (spec := unifSpec + specAnsAt W ans₁) (.inl u) :
        OracleComp (unifSpec + specAnsAt W ans₁) (unifSpec.Range u))
    | .inr q => (fun s : { a : W.Range q // ShortAnsAt W ans₁ q a } =>
        (⟨s.1, le_trans s.2 (Nat.add_le_add_left (hle q) _)⟩ :
          { a : W.Range q // ShortAnsAt W ans₂ q a })) <$>
        (OracleSpec.query (spec := unifSpec + specAnsAt W ans₁) (.inr q) :
          OracleComp (unifSpec + specAnsAt W ans₁) { a : W.Range q // ShortAnsAt W ans₁ q a })
  have hFac : ∀ Z : OracleComp (unifSpec + W) α,
      simulateQ narrow (simulateQ (restrictAnsAt (spec := W) ans₂) Z) =
        simulateQ (restrictAnsAt (spec := W) ans₁) Z :=
    simulateQ_comp (restrictAnsAt (spec := W) ans₂) narrow (restrictAnsAt (spec := W) ans₁) fun t => by
      rcases t with u | q
      · exact simulateQ_spec_query _ (Sum.inl u)
      · dsimp only [restrictAnsAt]; rw [simulateQ_map, simulateQ_oq]
        dsimp only [narrow]; rw [Functor.map_map]; rfl
  unfold eqOnAnsAt at h ⊢; rw [← hFac X, ← hFac Y, h]

/-! ## §2. `IsQueryBoundP` & `evalHonestProb` -/

private theorem isQueryBoundP_simulateQ_imp {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂))
    (P₁ : ι₁ → Prop) [DecidablePred P₁] (P₂ : ι₂ → Bool)
    (h0 : ∀ q, ¬ P₁ q → IsQueryBoundP (impl q) (fun x => P₂ x = true) 0)
    (h1 : ∀ q, P₁ q → IsQueryBoundP (impl q) (fun x => P₂ x = true) 1)
    {α : Type} (X : OracleComp spec₁ α) {m : ℕ} (h : IsQueryBoundP X P₁ m) :
    IsQueryBoundP (simulateQ impl X) (fun x => P₂ x = true) m := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure a => rw [simulateQ_pure]; exact (isQueryBoundP_pure _ a 0).mono (Nat.zero_le m)
  | query_bind t _ ih =>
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
  | query_bind u _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query]; exact (isQueryBoundP_bind (hf u) fun v _ => ih v).mono (by omega)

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
    IsQueryBoundP (simulateQ (routeMPrimToSigDdh ℓ Pt sP) X) (fun q => P₂ q = true) m := by
  have hq0 : ∀ q : (PrimBaseSpec + sigAndDdhSpec).Domain, P₂ q ≠ true →
      IsQueryBoundP (liftM ((PrimBaseSpec + sigAndDdhSpec).query q) : OracleComp _ _) (fun x => P₂ x = true) 0 :=
    fun q hq => (isQueryBoundP_query_iff (spec := PrimBaseSpec + sigAndDdhSpec) _ _ 0).2 (fun h' => absurd h' hq)
  have hq1 : ∀ q : (PrimBaseSpec + sigAndDdhSpec).Domain,
      IsQueryBoundP (liftM ((PrimBaseSpec + sigAndDdhSpec).query q) : OracleComp _ _) (fun x => P₂ x = true) 1 :=
    fun _ => (isQueryBoundP_query_iff (spec := PrimBaseSpec + sigAndDdhSpec) _ _ 1).2 (fun _ => Nat.zero_lt_one)
  refine isQueryBoundP_simulateQ_imp (routeMPrimToSigDdh ℓ Pt sP) P₁ P₂ (fun t ht => ?_) (fun t ht => ?_) X h
  · rcases t with u | ((pq | spq) | (sq | dq))
    · exact hq0 _ (by simp [(hU u).1])
    · exact hq0 _ fun hp => absurd ((hP pq).1 hp) ht
    · exact isQueryBoundP_coinZero _ P₂ (fun u => hq0 _ (by simp [(hU u).1])) _
    · exact hq0 _ fun hs => absurd ((hSig sq).1 hs) ht
    · exact hq0 _ fun hd => absurd ((hDdh dq).1 hd) ht
  · rcases t with u | ((pq | spq) | (sq | dq))
    · exact absurd ht (hU u).2
    · exact hq1 _
    · exact absurd ht (hS spq)
    · exact hq1 _
    · exact hq1 _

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
      · exact (isQueryBoundP_query_iff (spec := PrimBaseSpec) _ _ 0).2 (by simp [isPrimQuery₀])
      · exact absurd (by simp) ht
      · exact isQueryBoundP_coinZero _ isPrimQuery₀ (fun u =>
          (isQueryBoundP_query_iff (spec := PrimBaseSpec) _ _ 0).2 (by simp [isPrimQuery₀])) _)
    (fun t ht => by
      rcases t with u | (pq | spq)
      · simp at ht
      · exact (isQueryBoundP_query_iff (spec := PrimBaseSpec) _ _ 1).2 (fun _ => Nat.zero_lt_one)
      · simp at ht)
    X h

@[expose] def attachSupportAux {α : Type} (m : ProbComp α) :
    (y : ProbComp α) → (∀ a ∈ support y, a ∈ support m) → ProbComp { x : α // x ∈ support m } :=
  OracleComp.construct
    (C := fun y => (∀ a ∈ support y, a ∈ support m) → ProbComp { x : α // x ∈ support m })
    (fun a ha => pure ⟨a, ha a (by simp)⟩)
    (fun u _ rec hsub =>
      liftM (unifSpec.query u) >>= fun v =>
        rec v (fun a ha => hsub a ((mem_support_bind_iff _ _ _).2 ⟨v, by simp, ha⟩)))

@[expose] def attachSupportProb {α β : Type} (m : ProbComp α) {P : α → Prop}
    (f : (a : α) → P a → β) (hP : ∀ a ∈ support m, P a) : ProbComp β :=
  (fun s => f s.1 (hP s.1 s.2)) <$> attachSupportAux m m (fun _ h => h)

private theorem id_map_attachSupportProb {α : Type} (m : ProbComp α) {P : α → Prop}
    (hP : ∀ a ∈ support m, P a) :
    Subtype.val <$> attachSupportProb m (fun a ha => (⟨a, ha⟩ : { a : α // P a })) hP = m := by
  unfold attachSupportProb; rw [Functor.map_map]
  suffices hId : ∀ (y : ProbComp α) (hsub : ∀ a ∈ support y, a ∈ support m),
      Subtype.val <$> attachSupportAux m y hsub = y from hId m (fun _ h => h)
  intro y; induction y using OracleComp.inductionOn with
  | pure a => intro _; exact map_pure _ _
  | query_bind u mx ih =>
    intro hsub
    change Subtype.val <$> (liftM (unifSpec.query u) >>= fun v => attachSupportAux m (mx v) _) =
      liftM (unifSpec.query u) >>= mx
    rw [map_bind]; exact bind_congr fun v => ih v _

/-- Evaluate `unifSpec + specHonest W honestW` into `ProbComp` whenever `impl` produces `honestW`. -/
@[expose] def evalHonestProb {ι : Type} {W : OracleSpec ι}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    (impl : QueryImpl W ProbComp) (hHon : ∀ q a, a ∈ support (impl q) → honestW q a) :
    QueryImpl (unifSpec + specHonest W honestW) ProbComp where
  toFun
  | .inl u => (query (spec := unifSpec) u : ProbComp (unifSpec.Range u))
  | .inr q => attachSupportProb (impl q) (fun a ha => ⟨a, ha⟩) (hHon q)

theorem simulateQ_evalHonestProb_restrictHonest {ι : Type} {W : OracleSpec ι}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    (impl : QueryImpl W ProbComp) (hHon : ∀ q a, a ∈ support (impl q) → honestW q a)
    {α : Type} (Z : OracleComp (unifSpec + W) α) :
    simulateQ (evalHonestProb impl hHon) (simulateQ (restrictHonest honestW) Z) =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Z :=
  simulateQ_comp (restrictHonest honestW) (evalHonestProb impl hHon)
    (QueryImpl.ofLift unifSpec ProbComp + impl) (fun t => by
      rcases t with u | q
      · exact simulateQ_spec_query _ _
      · dsimp only [restrictHonest]; rw [simulateQ_map, simulateQ_spec_query]
        exact id_map_attachSupportProb (impl q) (hHon q)) Z

/-! ## §3. Lifted 1-Stage & 2-Stage `MPrim` Kernels (`mprimEval1`, `mprimStage1`, `mprimStage2`) -/

/-- Embed `unifSpec + (primSpec + sigAndDdhSpec)` into `unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)`. -/
@[expose] def embedSigDdh (ℓ : ℕ) (Pt : Type) :
    QueryImpl (unifSpec + (primSpec + sigAndDdhSpec))
      (OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec))) where
  toFun
  | .inl u => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inl u) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (unifSpec.Range u))
  | .inr (.inl pq) => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inr (.inl (.inl pq))) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (primSpec.Range pq))
  | .inr (.inr cq) => (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inr (.inr cq)) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (sigAndDdhSpec.Range cq))

/-- Embed `unifSpec + primSpec` into `unifSpec + MPrimGA ℓ Pt`. -/
@[expose] def embedPrimOnly (ℓ : ℕ) (Pt : Type) :
    QueryImpl (unifSpec + primSpec) (OracleComp (unifSpec + MPrimGA ℓ Pt)) where
  toFun
  | .inl u => (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) :
        OracleComp (unifSpec + MPrimGA ℓ Pt) (unifSpec.Range u))
  | .inr pq => (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inr (.inl pq)) :
        OracleComp (unifSpec + MPrimGA ℓ Pt) (primSpec.Range pq))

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

/-! ## §4. Internal Kernel Commutation & `eqOnAnsAt` Transfer Helpers -/

section PrivateHelpers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private theorem mprimAnsHonest_of_mprimProbImpl [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q)
    (ha : a ∈ support (mprimProbImpl ℓ Pt MP q)) : MPrimAnsHonest ℓ Pt MP q a := by
  rcases q with pq | spq
  · exact ⟨ha, primImpl_shortAnsAt hP hSpqr pq a ha⟩
  · exact ⟨ha, sessPrimImpl_shortAnsAt ℓ Pt hPt MP.sP.C MP.sP.K MP.sP.Dh
      MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq a ha⟩

private theorem liftM_eq_simulateQ_inl {ι α : Type} {W : OracleSpec ι} (m : ProbComp α) :
    (liftM m : OracleComp (unifSpec + W) α) =
      simulateQ (QueryImpl.mk fun u => (query (spec := unifSpec + W) (.inl u) : OracleComp _ _)) m := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
    change ((query (spec := unifSpec + W) (.inl u) : OracleComp _ _) >>=
      fun v => (liftM (mx v) : OracleComp (unifSpec + W) α)) = _
    rw [simulateQ_bind, simulateQ_spec_query]; exact bind_congr ih

private theorem simulateQ_liftCoins_prob {ι : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec ProbComp) (f : QueryImpl unifSpec (OracleComp spec))
    (hf : ∀ u, simulateQ impl (f u) = query u) {α : Type} (m : ProbComp α) :
    simulateQ impl (simulateQ f m) = m := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u _ ih => rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, hf u]; exact bind_congr ih

private theorem simulateQ_stateful_liftCoins {σ α : Type} (P : Primitives)
    (chalS : QueryImpl sigAndDdhSpec (StateT σ ProbComp)) (m : ProbComp α) (s : σ) :
    (simulateQ (((primBaseImpl P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (QueryImpl.mk fun u => (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl u)) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec u))) m)).run s =
      (StateT.lift m : StateT σ ProbComp α).run s := by
  induction m using OracleComp.inductionOn generalizing s with
  | pure _ => simp [StateT.run_lift]
  | query_bind u _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind, simulateQ_oq]
    simp only [QueryImpl.add_apply_inl]
    rw [primBaseImpl_liftTarget_inl_run, StateT.run_lift, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
    simp only [Function.comp_apply, pure_bind]
    exact bind_congr fun v => by rw [ih v s, StateT.run_lift]

private theorem simulateQ_stateful_routeUnifAssoc_liftM {σ α : Type} (P : Primitives)
    (chalS : QueryImpl sigAndDdhSpec (StateT σ ProbComp)) (m : ProbComp α) (s : σ) :
    (simulateQ (((primBaseImpl P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec)
          (liftM m : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α))).run s =
      (StateT.lift m : StateT σ ProbComp α).run s := by
  rw [liftM_eq_simulateQ_inl,
      simulateQ_comp _ (routeUnifAssoc primSpec sigAndDdhSpec)
        (QueryImpl.mk fun u => (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl u)) : OracleComp _ _))
        (fun _ => simulateQ_oq _ _) m]
  exact simulateQ_stateful_liftCoins P chalS m s

private theorem simulateQ_primBaseImpl_liftM_local {α : Type} (P : Primitives) (m : ProbComp α) :
    simulateQ (primBaseImpl P) (liftM m : OracleComp (unifSpec + primSpec) α) = m := by
  rw [liftM_eq_simulateQ_inl]; exact simulateQ_liftCoins_prob _ _ (fun u => by rw [simulateQ_oq]; rfl) m

private theorem liftM_bind_step {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {α aOut β : Type} (F : OracleComp (unifSpec + G) aOut → OracleComp (unifSpec + W) β)
    (hInl : ∀ (u : ℕ) (k : unifSpec.Range u → OracleComp (unifSpec + G) aOut),
      F ((liftM ((unifSpec + G).query (.inl u)) : OracleComp (unifSpec + G) _) >>= k) =
        (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) _) >>= fun v => F (k v))
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) :
    F ((liftM m : OracleComp (unifSpec + G) α) >>= k) =
      (liftM m : OracleComp (unifSpec + W) α) >>= fun a => F (k a) := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
    change F (((liftM ((unifSpec + G).query (.inl u)) : OracleComp _ _) >>=
        fun v => (liftM (mx v) : OracleComp (unifSpec + G) α)) >>= k) =
      ((liftM ((unifSpec + W).query (.inl u)) : OracleComp _ _) >>=
        fun v => (liftM (mx v) : OracleComp (unifSpec + W) α)) >>= _
    rw [bind_assoc, bind_assoc, hInl]; exact bind_congr ih

private theorem runRAMHandleLoop_liftM_bind {ιG ιW α aOut : Type} {G : OracleSpec ιG}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStep game cAOut
        ((liftM m : OracleComp (unifSpec + G) α) >>= k) fuel snap =
      (liftM m : OracleComp (unifSpec + W) α) >>= fun a =>
        runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStep game cAOut (k a) fuel snap :=
  liftM_bind_step (fun oa' => runRAMHandleLoop w RAMMacros.none handleP tStep game cAOut oa' fuel snap)
    (fun _ _ => by dsimp only [runRAMHandleLoop]; rw [OracleComp.construct_query_bind]; rfl) m k

private theorem simulateQ_stateless_eq_of_honest {ι : Type} {W : OracleSpec ι}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    (impl : QueryImpl W ProbComp) (hHon : ∀ q a, a ∈ support (impl q) → honestW q a)
    {α : Type} {X Y : OracleComp (unifSpec + W) α}
    (hEq : simulateQ (restrictHonest honestW) X = simulateQ (restrictHonest honestW) Y) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) X =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Y := by
  rw [← simulateQ_evalHonestProb_restrictHonest impl hHon X,
      ← simulateQ_evalHonestProb_restrictHonest impl hHon Y, hEq]

private theorem support_embed_restrictHonest {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    {H₁ : (q : W₁.Domain) → W₁.Range q → Prop} {H₂ : (q : W₂.Domain) → W₂.Range q → Prop}
    (emb : QueryImpl (unifSpec + W₁) (OracleComp (unifSpec + W₂)))
    (hInr : ∀ q a, a ∈ support (simulateQ (restrictHonest H₂) (emb (.inr q))) → H₁ q a)
    {α : Type} (Z : OracleComp (unifSpec + W₁) α) {x : α}
    (hx : x ∈ support (simulateQ (restrictHonest H₂) (simulateQ emb Z))) :
    x ∈ supportHonest H₁ Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ =>
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp [supportHonest]
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, mem_support_bind_iff] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    dsimp only [supportHonest]; rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with u | q
    · exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp [Pqxdh.UnboundedAssembly.restrictHonest], ih v hxv⟩
    · dsimp only [Pqxdh.UnboundedAssembly.restrictHonest]
      rw [bind_map_left, mem_support_bind_iff]; exact ⟨⟨v, hInr q v hv⟩, by simp, ih v hxv⟩

private theorem support_embedSigDdh_restrictHonest [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt}
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) {α : Type}
    (Z : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α) {x : α}
    (hx : x ∈ support (simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (simulateQ (embedSigDdh ℓ Pt) Z))) :
    x ∈ supportHonest SigDdhAnsHonest Z :=
  support_embed_restrictHonest (embedSigDdh ℓ Pt) (fun q a ha => by
    rcases q with pq | cq <;>
      (dsimp only [embedSigDdh] at ha; rw [simulateQ_spec_query] at ha
       dsimp only [restrictHonest] at ha; rw [support_map, Set.mem_image] at ha
       obtain ⟨⟨_, h⟩, -, rfl⟩ := ha)
    · exact ⟨MP.P, hP, hSpqr, h.1⟩
    · exact h.1) Z hx

private theorem support_embedPrimOnly_restrictHonest [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt}
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) {α : Type}
    (Z : OracleComp (unifSpec + primSpec) α) {x : α}
    (hx : x ∈ support (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (simulateQ (embedPrimOnly ℓ Pt) Z))) :
    x ∈ supportHonest PrimAnsHonest Z :=
  support_embed_restrictHonest (embedPrimOnly ℓ Pt) (fun pq a ha => by
    dsimp only [embedPrimOnly] at ha; rw [simulateQ_spec_query] at ha
    dsimp only [restrictHonest] at ha; rw [support_map, Set.mem_image] at ha
    obtain ⟨⟨_, h⟩, -, rfl⟩ := ha; exact ⟨MP.P, hP, hSpqr, h.1⟩) Z hx

private theorem simulateQ_primBaseImpl_routeMPrimToPrimBase [Inhabited Pt] (MP : ModelPrimBundle ℓ Pt)
    {α : Type} (X : OracleComp (unifSpec + MPrimGA ℓ Pt) α) :
    simulateQ (primBaseImpl MP.P) (simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) X) =
      simulateQ (simMPrimCoin ℓ Pt MP) X :=
  simulateQ_comp (routeMPrimToPrimBase ℓ Pt MP.sP) (primBaseImpl MP.P) (simMPrimCoin ℓ Pt MP)
    (fun t => by
      rcases t with _ | (_ | _)
      · exact simulateQ_spec_query _ _
      · exact simulateQ_spec_query _ _
      · exact simulateQ_liftCoins_prob (primBaseImpl MP.P) _ (fun _ => by rw [simulateQ_oq]; rfl) _) X

private theorem simulateQ_stateful_routeMPrimToSigDdh [BitCodec Pt] [Inhabited Pt] {σ α : Type}
    (MP : ModelPrimBundle ℓ Pt) (chalS : QueryImpl sigAndDdhSpec (StateT σ ProbComp))
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) α) (s : σ) :
    let uImpl : QueryImpl unifSpec (StateT σ ProbComp) := QueryImpl.mk fun u => ((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) (.inl u)
    let mpLift : QueryImpl (MPrimGA ℓ Pt) (StateT σ ProbComp) := (mprimProbImpl ℓ Pt MP).liftTarget (StateT σ ProbComp)
    (simulateQ (((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) X)).run s =
      (simulateQ (uImpl + (mpLift + chalS)) X).run s :=
  simulateQ_comp_stateT (routeMPrimToSigDdh ℓ Pt MP.sP)
    (((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS) _ (fun t s' => by
      rcases t with _ | ((_ | _) | _)
      · dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]; rfl
      · dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]; rfl
      · exact simulateQ_stateful_liftCoins MP.P chalS _ s'
      · dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]; rfl) X s

private theorem simulateQ_stateless_routeMPrimToSigDdh [BitCodec Pt] [Inhabited Pt] {α : Type}
    (MP : ModelPrimBundle ℓ Pt) (chalImpl : QueryImpl sigAndDdhSpec ProbComp)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) α) :
    simulateQ (primBaseImpl MP.P + chalImpl) (simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) X) =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + (mprimProbImpl ℓ Pt MP + chalImpl)) X :=
  simulateQ_comp (routeMPrimToSigDdh ℓ Pt MP.sP) (primBaseImpl MP.P + chalImpl) _ (fun t => by
    rcases t with _ | ((_ | _) | _)
    · exact simulateQ_spec_query _ _
    · exact simulateQ_spec_query _ _
    · exact simulateQ_liftCoins_prob (primBaseImpl MP.P + chalImpl) _ (fun _ => by rw [simulateQ_oq]; rfl) _
    · exact simulateQ_spec_query _ _) X

private theorem coupPure_simMPrimCoin_of_honest [BitCodec Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {α β : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + MPrimGA ℓ Pt) α} {Y : OracleComp (unifSpec + MPrimGA ℓ Pt) β}
    (hC : CoupPure Rel (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) X)
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) Y)) :
    CoupPure Rel (simulateQ (simMPrimCoin ℓ Pt MP) X) (simulateQ (simMPrimCoin ℓ Pt MP) Y) := by
  have hImplEq : simMPrimCoin ℓ Pt MP = QueryImpl.ofLift unifSpec ProbComp + mprimProbImpl ℓ Pt MP := by
    apply QueryImpl.ext; intro t; rcases t with _ | (_ | _) <;> rfl
  rw [hImplEq, ← simulateQ_evalHonestProb_restrictHonest (mprimProbImpl ℓ Pt MP) (mprimAnsHonest_of_mprimProbImpl hPt hP hSpqr) X,
      ← simulateQ_evalHonestProb_restrictHonest (mprimProbImpl ℓ Pt MP) (mprimAnsHonest_of_mprimProbImpl hPt hP hSpqr) Y]
  exact coupPure_simulateQ _ hC

private theorem simulateQ_simMPrimCoin_eq_of_honest [BitCodec Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {α : Type} {X Y : OracleComp (unifSpec + MPrimGA ℓ Pt) α}
    (hEq : simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) X = simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) Y) :
    simulateQ (simMPrimCoin ℓ Pt MP) X = simulateQ (simMPrimCoin ℓ Pt MP) Y :=
  CoupPure.eq (coupPure_simMPrimCoin_of_honest hPt MP hP hSpqr (CoupPure.of_eq hEq))

private theorem simulateQ_routeMPrimToSigDdh_embedSigDdh (sP : SessPrimBundle ℓ Pt) {α : Type}
    (Z : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α) :
    simulateQ (routeMPrimToSigDdh ℓ Pt sP) (simulateQ (embedSigDdh ℓ Pt) Z) =
      simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) Z :=
  simulateQ_comp (embedSigDdh ℓ Pt) (routeMPrimToSigDdh ℓ Pt sP) (routeUnifAssoc primSpec sigAndDdhSpec)
    (fun t => by rcases t with _ | (_ | _) <;> exact simulateQ_spec_query _ _) Z

private theorem simulateQ_simMPrimCoin_embedPrimOnly (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (Z : OracleComp (unifSpec + primSpec) α) :
    simulateQ (simMPrimCoin ℓ Pt MP) (simulateQ (embedPrimOnly ℓ Pt) Z) =
      simulateQ (primBaseImpl MP.P) Z :=
  simulateQ_comp (embedPrimOnly ℓ Pt) (simMPrimCoin ℓ Pt MP) (primBaseImpl MP.P)
    (fun t => by rcases t with _ | _ <;> exact simulateQ_spec_query _ _) Z

private theorem simulateQ_stateful_routeMPrimToSigDdh_mprimEval1 [Inhabited Pt]
    {ιG ιT σ : Type} {G : OracleSpec ιG} {T : OracleSpec ιT} {In Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (chalS : QueryImpl sigAndDdhSpec (StateT σ ProbComp))
    (R : OracleRAMTransducer) (w : ℕ)
    (ws : TransducerWireSpec G (primSpec + sigAndDdhSpec) T In Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x : In) (qFuel : ℕ) (s₀ : σ) :
    (simulateQ (((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) (mprimEval1 ℓ Pt R w ws oa x qFuel))).run s₀ =
      (simulateQ (((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS)
        (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec)
          (R.evalKernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G) oa) x qFuel))).run s₀ := by
  let envS := ((primBaseImpl MP.P).liftTarget (StateT σ ProbComp)) + chalS
  have hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (fuel : ℕ) (snap : RAMSnapshot R.r) (s : σ),
      (simulateQ envS (simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP)
        (mprimHandleLoop ℓ Pt w R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa' fuel snap))).run s =
      (simulateQ envS (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec)
        (runRAMHandleLoop w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
          (simulateQ (simMPrimAdv ℓ Pt MP G) oa') fuel snap))).run s := by
    intro oa'; induction oa' with
    | pure _ => intro _ _ _; rfl
    | queryBind q _ ih =>
      intro fuel snap s; rcases q with u | ((pq | spq) | kq)
      · change (simulateQ envS (simulateQ _ ((query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inl u) : OracleComp _ _) >>= _))).run s =
          (simulateQ envS (simulateQ _ ((query (spec := unifSpec + (primSpec + sigAndDdhSpec)) (.inl u) : OracleComp _ _) >>= _))).run s
        rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, StateT.run_bind]
        dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]
        conv_rhs => rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, StateT.run_bind]
                    dsimp only [routeUnifAssoc]; rw [simulateQ_oq]
        exact bind_congr fun p => ih p.1 fuel snap p.2
      · change (simulateQ envS (simulateQ _ ((query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inr (.inl (.inl pq))) : OracleComp _ _) >>= _))).run s =
          (simulateQ envS (simulateQ _ (runRAMHandleLoop _ _ _ _ _ _ ((liftM _ : OracleComp (unifSpec + G) _) >>= _) fuel snap))).run s
        rw [runRAMHandleLoop_liftM_bind]
        conv_lhs => rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, StateT.run_bind]
                    dsimp only [routeMPrimToSigDdh]; rw [simulateQ_oq]
        conv_rhs => rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_stateful_routeUnifAssoc_liftM MP.P chalS _ s]
        exact bind_congr fun p => ih p.1 fuel snap p.2
      · change (simulateQ envS (simulateQ _ ((query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inr (.inl (.inr spq))) : OracleComp _ _) >>= _))).run s =
          (simulateQ envS (simulateQ _ (runRAMHandleLoop _ _ _ _ _ _ ((liftM _ : OracleComp (unifSpec + G) _) >>= _) fuel snap))).run s
        rw [runRAMHandleLoop_liftM_bind]
        conv_lhs => rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, StateT.run_bind]
                    dsimp only [routeMPrimToSigDdh]; rw [simulateQ_stateful_liftCoins MP.P chalS _ s]
        conv_rhs => rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_stateful_routeUnifAssoc_liftM MP.P chalS _ s]
        exact bind_congr fun p => ih p.1 fuel snap p.2
      · cases fuel with
        | zero => rfl
        | succ fuel' =>
          change (simulateQ envS (simulateQ _ (simulateQ (embedSigDdh ℓ Pt) _ >>= _))).run s =
            (simulateQ envS (simulateQ _ (evalRAMPhase _ _ _ _ _ _ >>= _))).run s
          conv_lhs => rw [simulateQ_bind, simulateQ_routeMPrimToSigDdh_embedSigDdh, simulateQ_bind, StateT.run_bind]
          conv_rhs => rw [simulateQ_bind, simulateQ_bind, StateT.run_bind]
          exact bind_congr fun ⟨⟨respBits, snap'⟩, s'⟩ => ih (ws.game.decR kq respBits) fuel' snap' s'
  unfold mprimEval1 OracleRAMTransducer.evalKernel
  simp only [simulateQ_bind, simulateQ_routeMPrimToSigDdh_embedSigDdh, StateT.run_bind]
  refine bind_congr fun ⟨⟨_, snap₀⟩, s₁⟩ => ?_
  rw [hLoop oa qFuel snap₀ s₁]
  exact bind_congr fun ⟨⟨_, _⟩, _⟩ => by simp only [simulateQ_pure]

private theorem simulateQ_stateless_routeMPrimToSigDdh_mprimEval1 [Inhabited Pt]
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT} {In Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (chalImpl : QueryImpl sigAndDdhSpec ProbComp)
    (R : OracleRAMTransducer) (w : ℕ)
    (ws : TransducerWireSpec G (primSpec + sigAndDdhSpec) T In Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x : In) (qFuel : ℕ) :
    simulateQ (primBaseImpl MP.P + chalImpl) (simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) (mprimEval1 ℓ Pt R w ws oa x qFuel)) =
      simulateQ (primBaseImpl MP.P + chalImpl) (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec)
        (R.evalKernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G) oa) x qFuel)) := by
  let chalS : QueryImpl sigAndDdhSpec (StateT Unit ProbComp) := chalImpl.liftTarget (StateT Unit ProbComp)
  have hLiftEq : ∀ Z : OracleComp (PrimBaseSpec + sigAndDdhSpec) Out,
      Prod.fst <$> (simulateQ (((primBaseImpl MP.P).liftTarget (StateT Unit ProbComp)) + chalS) Z).run () =
        simulateQ (primBaseImpl MP.P + chalImpl) Z := fun Z => by
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, simulateQ_bind, simulateQ_spec_query]
      rcases q with _ | _ <;>
        (change (StateT.lift _).run () >>= _ = _; simp only [StateT.run_lift, bind_assoc, pure_bind]; exact bind_congr ih)
  rw [← hLiftEq, ← hLiftEq, simulateQ_stateful_routeMPrimToSigDdh_mprimEval1 MP chalS R w ws oa x qFuel ()]

private def MPrimMidRel {ιG : Type} {G : OracleSpec ιG} {r : ℕ} (MP : ModelPrimBundle ℓ Pt) :
    RAMTransducerMid G Bool r → RAMTransducerMid (MPrimGA ℓ Pt + G) Bool r → Prop
  | .done b₁ s₁, .done b₂ s₂ => b₁ = b₂ ∧ s₁ = s₂
  | .paused t₁ s₁ cont₁, .paused (.inr t₂) s₂ cont₂ =>
      ∃ h : t₁ = t₂, s₁ = s₂ ∧ ∀ resp, cont₁ resp = simulateQ (simMPrimAdv ℓ Pt MP G) (cont₂ (h ▸ resp))
  | _, _ => False

private theorem coupPure_simMPrimCoin_mprimStage1 [Inhabited Pt]
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT} {In₁ Ch In₂ Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (R : TwoStageRAMTransducer) (w : ℕ)
    (ws : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x₁ : In₁) (qFuel₁ : ℕ) :
    CoupPure (fun x y => x.1 = y.1 ∧ MPrimMidRel MP x.2 y.2)
      (simulateQ (primBaseImpl MP.P) (R.eval1Kernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G) oa) x₁ qFuel₁))
      (simulateQ (simMPrimCoin ℓ Pt MP) (mprimStage1 ℓ Pt R w ws oa x₁ qFuel₁)) := by
  unfold TwoStageRAMTransducer.eval1Kernel mprimStage1
  rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]
  refine CoupPure.bind (CoupPure.refl _) fun ⟨_, snap₀⟩ _ hEq0 => ?_; cases hEq0
  have hLiftS1 : ∀ {α : Type} (m : ProbComp α) k fuel snap,
      runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
          (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
          ((liftM m : OracleComp (unifSpec + G) α) >>= k) fuel snap =
        (liftM m : OracleComp (unifSpec + primSpec) α) >>= fun a =>
          runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (k a) fuel snap :=
    fun m k fuel snap => liftM_bind_step
      (fun oa' => runRAMStage1Loop w RAMMacros.none R.handlePreP _ R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa' fuel snap)
      (fun _ _ => by dsimp only [runRAMStage1Loop]; rw [OracleComp.construct_query_bind]; rfl) m k
  have hDone : ∀ (b : Bool) (snap : RAMSnapshot R.r),
      let step := evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap (ws.cAOut.encode b)
      CoupPure (fun x y => x.1 = y.1 ∧ MPrimMidRel MP x.2 y.2)
        (simulateQ (primBaseImpl MP.P) (step >>= fun p => pure (ws.cCh.decodeOut p.1, (RAMTransducerMid.done b p.2 : RAMTransducerMid G Bool R.r))))
        (simulateQ (simMPrimCoin ℓ Pt MP) (simulateQ (embedPrimOnly ℓ Pt) step >>= fun p => pure (ws.cCh.decodeOut p.1, (RAMTransducerMid.done b p.2 : RAMTransducerMid (MPrimGA ℓ Pt + G) Bool R.r)))) := fun b snap => by
    dsimp only; rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]
    refine CoupPure.bind (CoupPure.refl _) fun _ _ h => ?_; cases h; simp only [simulateQ_pure]; exact CoupPure.pure ⟨rfl, rfl, rfl⟩
  suffices hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (fuel : ℕ) (snap : RAMSnapshot R.r),
      CoupPure (fun x y => x.1 = y.1 ∧ MPrimMidRel MP x.2 y.2)
        (simulateQ (primBaseImpl MP.P) (runRAMStage1Loop w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (simulateQ (simMPrimAdv ℓ Pt MP G) oa') fuel snap))
        (simulateQ (simMPrimCoin ℓ Pt MP) (mprimCoinStage1Loop ℓ Pt w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa' fuel snap)) from hLoop oa qFuel₁ snap₀
  intro oa'; induction oa' with
  | pure b => intro _ snap; exact hDone b snap
  | queryBind q _ ih =>
    intro fuel snap; rcases q with u | (mpq | kq)
    · change CoupPure _ (simulateQ _ ((query (spec := unifSpec + primSpec) (.inl u) : OracleComp _ _) >>= _))
        (simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) : OracleComp _ _) >>= _))
      rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, simulateQ_oq]
      exact CoupPure.bind (CoupPure.refl _) fun v _ h => by subst h; exact ih v fuel snap
    · rcases mpq with pq | spq <;>
        (change CoupPure _ (simulateQ _ (runRAMStage1Loop _ _ _ _ _ _ _ _ _ ((liftM _ : OracleComp (unifSpec + G) _) >>= _) fuel snap))
           (simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inr _) : OracleComp _ _) >>= _));
         rw [hLiftS1, simulateQ_bind, simulateQ_primBaseImpl_liftM_local, simulateQ_bind, simulateQ_oq];
         exact CoupPure.bind (CoupPure.refl _) fun v _ h => by subst h; exact ih v fuel snap)
    · cases fuel with
      | zero => exact hDone ws.cAOut.defaultVal snap
      | succ fuel' =>
        change CoupPure _ (simulateQ _ (evalRAMPhase _ _ _ _ _ _ >>= _)) (simulateQ _ (simulateQ (embedPrimOnly ℓ Pt) _ >>= _))
        rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]
        refine CoupPure.bind (CoupPure.refl _) fun ⟨outBits, snap'⟩ _ hEq => ?_; cases hEq
        rcases outBits with _ | ⟨_ | _, tl⟩
        · exact ih (ws.game.decR kq []) fuel' snap'
        · exact ih (ws.game.decR kq tl) fuel' snap'
        · simp only [simulateQ_pure]; exact CoupPure.pure ⟨rfl, rfl, rfl, fun _ => rfl⟩

private theorem simulateQ_simMPrimCoin_mprimStage2 [Inhabited Pt]
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT} {In₁ Ch In₂ Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (R : TwoStageRAMTransducer) (w : ℕ)
    (ws : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    {mid₁ : RAMTransducerMid G Bool R.r} {mid₂ : RAMTransducerMid (MPrimGA ℓ Pt + G) Bool R.r}
    (hMid : MPrimMidRel MP mid₁ mid₂) (x₂ : In₂) (qFuel₂ : ℕ) :
    simulateQ (primBaseImpl MP.P) (R.eval2Kernel w RAMMacros.none ws mid₁ x₂ qFuel₂) =
      simulateQ (simMPrimCoin ℓ Pt MP) (mprimStage2 ℓ Pt R w ws mid₂ x₂ qFuel₂) := by
  have hLoop : ∀ (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (fuel : ℕ) (snap : RAMSnapshot R.r),
      simulateQ (primBaseImpl MP.P) (runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut (simulateQ (simMPrimAdv ℓ Pt MP G) oa) fuel snap) =
        simulateQ (simMPrimCoin ℓ Pt MP) (mprimCoinHandleLoop ℓ Pt w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut oa fuel snap) := by
    intro oa; induction oa with
    | pure _ => intro _ _; rfl
    | queryBind q _ ih =>
      intro fuel snap; rcases q with u | (mpq | kq)
      · change simulateQ _ ((query (spec := unifSpec + primSpec) (.inl u) : OracleComp _ _) >>= _) =
          simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) : OracleComp _ _) >>= _)
        rw [simulateQ_bind, simulateQ_oq, simulateQ_bind, simulateQ_oq]
        exact bind_congr fun v => ih v fuel snap
      · rcases mpq with pq | spq <;>
          (change simulateQ _ (runRAMHandleLoop _ _ _ _ _ _ ((liftM _ : OracleComp (unifSpec + G) _) >>= _) fuel snap) =
             simulateQ _ ((query (spec := unifSpec + MPrimGA ℓ Pt) (.inr _) : OracleComp _ _) >>= _);
           rw [runRAMHandleLoop_liftM_bind, simulateQ_bind, simulateQ_primBaseImpl_liftM_local, simulateQ_bind, simulateQ_oq];
           exact bind_congr fun v => ih v fuel snap)
      · cases fuel with
        | zero => rfl
        | succ fuel' =>
          change simulateQ _ (evalRAMPhase _ _ _ _ _ _ >>= _) = simulateQ _ (simulateQ (embedPrimOnly ℓ Pt) _ >>= _)
          rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]
          exact bind_congr fun p => ih (ws.game.decR kq p.1) fuel' p.2
  rcases mid₁ with ⟨b₁, s₁⟩ | ⟨t₁, s₁, cont₁⟩ <;> rcases mid₂ with ⟨b₂, s₂⟩ | ⟨t₂ | t₂, s₂, cont₂⟩ <;> try exact False.elim hMid
  · obtain ⟨rfl, rfl⟩ := hMid; dsimp only [TwoStageRAMTransducer.eval2Kernel, mprimStage2]
    rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]; rfl
  · obtain ⟨rfl, rfl, hCont⟩ := hMid; dsimp only [TwoStageRAMTransducer.eval2Kernel, mprimStage2]
    rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]
    refine bind_congr fun ⟨respBits, snap₁⟩ => ?_
    rw [simulateQ_bind, simulateQ_bind, hCont (ws.game.decR t₁ respBits), hLoop]
    refine bind_congr fun ⟨_, _⟩ => ?_
    rw [simulateQ_bind, simulateQ_bind, simulateQ_simMPrimCoin_embedPrimOnly]; rfl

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

private theorem liftM_mem_support {ι : Type} {G : OracleSpec ι} {α : Type} {m : ProbComp α} {a : α}
    (hm : a ∈ support m) : a ∈ support (liftM m : OracleComp (unifSpec + G) α) := by
  induction m using OracleComp.inductionOn with
  | pure _ => simpa using hm
  | query_bind u m0 ih =>
    rcases (mem_support_bind_iff _ _ _).1 hm with ⟨v, _, hv⟩
    change a ∈ support ((query (spec := unifSpec + G) (.inl u) : OracleComp _ _) >>= fun v' =>
      (liftM (m0 v') : OracleComp (unifSpec + G) α))
    exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ih v hv⟩

private theorem advGameBounded_step_mprimAnsHonest [BitCodec Pt] {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {MP : ModelPrimBundle ℓ Pt} {game : GameWireCodec G} {qFuel n : ℕ} {counts : Fin 2 → ℕ}
    {mpq : (MPrimGA ℓ Pt).Domain}
    {mx : (MPrimGA ℓ Pt).Range mpq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool}
    (hBnd : AdvGameBounded game qFuel counts n
      (simulateQ (simMPrimAdv ℓ Pt MP G) (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inl mpq)) mx)))
    {a : (MPrimGA ℓ Pt).Range mpq} (hHon : MPrimAnsHonest ℓ Pt MP mpq a) :
    AdvGameBounded game qFuel counts n (simulateQ (simMPrimAdv ℓ Pt MP G) (mx a)) := by
  have hStep : ∀ {α : Type} (m : ProbComp α) (k : α → OracleComp (unifSpec + G) Bool) {a : α},
      AdvGameBounded game qFuel counts n ((liftM m : OracleComp (unifSpec + G) α) >>= k) →
      a ∈ support m → AdvGameBounded game qFuel counts n (k a) := by
    rintro _ _ _ _ ⟨ht, hk, hf⟩ ha
    exact ⟨isQueryBoundP_of_bind_right_mem_support _ _ _ (liftM_mem_support ha) ht,
     fun j => isQueryBoundP_of_bind_right_mem_support _ _ _ (liftM_mem_support ha) (hk j),
     allGameQueriesFit_of_liftM_bind hf ha⟩
  rcases mpq with pq | spq
  · exact hStep (primImpl MP.P pq) (fun v => simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) hBnd hHon.1
  · exact hStep (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq)
      (fun v => simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) hBnd hHon.1

private theorem advGameBounded_step_inl {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {MP : ModelPrimBundle ℓ Pt} {game : GameWireCodec G} {qFuel n : ℕ} {counts : Fin 2 → ℕ}
    {u : ℕ} {mx : unifSpec.Range u → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool}
    (hBnd : AdvGameBounded game qFuel counts n
      (simulateQ (simMPrimAdv ℓ Pt MP G) (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inl u) mx)))
    (v : unifSpec.Range u) : AdvGameBounded game qFuel counts n (simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) := by
  obtain ⟨hTot, hK, hFit⟩ := hBnd
  have hSim : simulateQ (simMPrimAdv ℓ Pt MP G) (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inl u) mx) =
      (liftM ((unifSpec + G).query (.inl u)) >>= fun w => simulateQ (simMPrimAdv ℓ Pt MP G) (mx w)) := rfl
  rw [hSim] at hTot hK hFit
  rw [isQueryBoundP_query_bind_iff] at hTot
  refine ⟨by simpa using hTot.2 v, fun k => ?_, hFit v⟩
  have hk := hK k; rw [isQueryBoundP_query_bind_iff] at hk; simpa [isGameKind] using hk.2 v

private theorem advGameBounded_step_game {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {MP : ModelPrimBundle ℓ Pt} {game : GameWireCodec G} {qFuel n : ℕ} {counts : Fin 2 → ℕ}
    (hKindLt : ∀ t : G.Domain, game.kind t < 2)
    {kq : G.Domain} {mx : G.Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool}
    (hBnd : AdvGameBounded game qFuel counts n
      (simulateQ (simMPrimAdv ℓ Pt MP G) (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr kq)) mx))) :
    let k : Fin 2 := ⟨game.kind kq, hKindLt kq⟩
    0 < qFuel ∧ 0 < counts k ∧ (BitCodec.encode kq).length ≤ n ∧
      ∀ resp, AdvGameBounded game (qFuel - 1) (Function.update counts k (counts k - 1)) n
        (simulateQ (simMPrimAdv ℓ Pt MP G) (mx resp)) := by
  intro k
  have hSim : simulateQ (simMPrimAdv ℓ Pt MP G) (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr kq)) mx) =
      (liftM ((unifSpec + G).query (.inr kq)) >>= fun w => simulateQ (simMPrimAdv ℓ Pt MP G) (mx w)) := rfl
  rw [hSim] at hBnd; obtain ⟨hTot, hK, hFit⟩ := hBnd; rw [isQueryBoundP_query_bind_iff] at hTot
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

/-- Unified handle-loop `eqOnAnsAt` congruence shared by `mprimEval1` and `mprimStage2`. -/
private theorem handleLoop_honest_congr [BitCodec Pt] {S : Setup} {r n : ℕ} {ιW : Type} {W_out : OracleSpec ιW}
    (MP : ModelPrimBundle ℓ Pt) (game : GameWireCodec (keyIndSpec S))
    (hKindLt : ∀ t : KeyIndQuery S, game.kind t < 2)
    (H_out : (q : W_out.Domain) → W_out.Range q → Prop)
    (loop : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool → ℕ → RAMSnapshot r →
      OracleComp (unifSpec + W_out) (Bool × RAMSnapshot r))
    (phase : KeyIndQuery S → RAMSnapshot r → OracleComp (unifSpec + W_out) (List Bool × RAMSnapshot r))
    (Inv : ℕ → (Fin 2 → ℕ) → RAMSnapshot r → Prop)
    (hInl : ∀ u k fuel snap,
      loop (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u) k) fuel snap =
        (query (spec := unifSpec + W_out) (.inl u) : OracleComp _ _) >>= fun v => loop (k v) fuel snap)
    (hMP : ∀ mpq k₁ k₂ fuel snap,
      (∀ a, MPrimAnsHonest ℓ Pt MP mpq a →
        simulateQ (restrictHonest H_out) (loop (k₁ a) fuel snap) = simulateQ (restrictHonest H_out) (loop (k₂ a) fuel snap)) →
      simulateQ (restrictHonest H_out) (loop (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mpq)) k₁) fuel snap) =
        simulateQ (restrictHonest H_out) (loop (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mpq)) k₂) fuel snap))
    (hG0 : ∀ kq k₁ k₂ snap,
      loop (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq)) k₁) 0 snap =
        loop (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq)) k₂) 0 snap)
    (hGSucc : ∀ kq k fuel' snap,
      loop (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq)) k) (fuel' + 1) snap =
        phase kq snap >>= fun p => loop (k (game.decR kq p.1)) fuel' p.2)
    (hStep : ∀ fuel' rem snap kq, 0 < rem ⟨game.kind kq, hKindLt kq⟩ → (BitCodec.encode kq).length ≤ n →
      Inv (fuel' + 1) rem snap → ∀ p ∈ support (simulateQ (restrictHonest H_out) (phase kq snap)),
        ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (.inr kq) (game.decR kq p.1) ∧
        Inv fuel' (Function.update rem ⟨game.kind kq, hKindLt kq⟩ (rem ⟨game.kind kq, hKindLt kq⟩ - 1)) p.2) :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot r),
      eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) oa₁ oa₂ →
      AdvGameBounded game fuel rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa₂) →
      Inv fuel rem snap →
      simulateQ (restrictHonest H_out) (loop oa₁ fuel snap) = simulateQ (restrictHonest H_out) (loop oa₂ fuel snap) := by
  intro oa₁; induction oa₁ with
  | pure _ => intro _ _ _ _ hEq _ _; have h := eqOnAnsAt_pure_left hEq; subst h; rfl
  | queryBind q k₁ ih =>
    intro oa₂ fuel rem snap hEq hB hHR; rcases q with u | (mpq | kq)
    · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      rw [hInl, hInl, simulateQ_bind, simulateQ_bind]
      exact bind_congr fun v => ih v (k₂ v) fuel rem snap (hk v) (advGameBounded_step_inl hB v) hHR
    · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      exact hMP mpq k₁ k₂ fuel snap fun a ha => ih a (k₂ a) fuel rem snap
        (hk a ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq a).2 (mprimAnsHonest_shortAnsAt mpq a ha)))
        (advGameBounded_step_mprimAnsHonest hB ha) hHR
    · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      cases fuel with
      | zero => rw [hG0]
      | succ fuel' =>
        obtain ⟨_, hkPos, hFitQ, hBNext⟩ := advGameBounded_step_game hKindLt hB
        rw [hGSucc, hGSucc, simulateQ_bind, simulateQ_bind]
        refine bind_congr_of_forall_mem_support _ fun p hMem => ?_
        obtain ⟨hSh, hHR'⟩ := hStep fuel' rem snap kq hkPos hFitQ hHR p hMem
        exact ih _ _ fuel' _ p.2 (hk _ hSh) (hBNext _) hHR'

private theorem restrictHonest_inr_bind_congr {ι : Type} {W : OracleSpec ι}
    {H : (q : W.Domain) → W.Range q → Prop} {α : Type} (q : W.Domain)
    {k₁ k₂ : W.Range q → OracleComp (unifSpec + W) α}
    (hk : ∀ a, H q a → simulateQ (restrictHonest H) (k₁ a) = simulateQ (restrictHonest H) (k₂ a)) :
    simulateQ (restrictHonest H) ((query (spec := unifSpec + W) (.inr q) : OracleComp _ _) >>= k₁) =
      simulateQ (restrictHonest H) ((query (spec := unifSpec + W) (.inr q) : OracleComp _ _) >>= k₂) := by
  rw [simulateQ_bind, simulateQ_bind, simulateQ_oq]; dsimp only [restrictHonest]
  rw [bind_map_left, bind_map_left]; exact bind_congr fun s => hk s.1 s.2

private theorem mprimEval1_honest_congr_adv [BitCodec Pt]
    {S : Setup} {ιT : Type} {T : OracleSpec ιT} {In Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R : OracleRAMTransducer) (w n qFuel : ℕ) (counts : Fin 2 → ℕ)
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) T In Unit Bool Out)
    (hGameEnc : ws.game.encQ = BitCodec.encode) (hKind : ws.game.kind = fun t => (keyIndQueryKind t).val)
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
  rw [handleLoop_honest_congr MP ws.game hKindLt (MPrimSigDdhHonest ℓ Pt MP)
    (mprimHandleLoop ℓ Pt w R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut)
    (fun kq snap => simulateQ (embedSigDdh ℓ Pt) (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game kq) snap (ws.game.encQ kq)))
    (RAMHandleLoopHonestResp ws R w RAMMacros.none 2 n SigDdhAnsHonest)
    (fun _ _ _ _ => rfl) (fun mpq _ _ _ _ ih => restrictHonest_inr_bind_congr (Sum.inl mpq) ih)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun fuel' rem snap kq hkPos hFitQ hHR p hMem => by
      obtain ⟨hCanR, hLenR, hHR'⟩ := hHR kq ⟨ws.game.kind kq, hKindLt kq⟩ rfl hkPos (by rwa [hGameEnc]) p (support_embedSigDdh_restrictHonest hP hSpqr _ hMem)
      exact ⟨by rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff, ← hCanR]; exact hLenR, hHR'⟩)
    X_B Y_B qFuel counts snap₀ hEqB hBnd (hHonChain x hx _ (support_embedSigDdh_restrictHonest hP hSpqr _ hMem0))]

private def MPrimMidEqAt [BitCodec Pt] {S : Setup} {ιT : Type} {T : OracleSpec ιT} {In₁ Ch In₂ Out : Type}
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

private theorem mprimStage1_honest_coup_adv [BitCodec Pt]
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
    CoupPure (fun a b => a.1 = b.1 ∧ MPrimMidEqAt MP R w n qFuel₂ ws honestIn₂ a.1 a.2 b.2)
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimStage1 ℓ Pt R w ws X_B x₁ qFuel₁))
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimStage1 ℓ Pt R w ws Y_B x₁ qFuel₁)) := by
  have hKindLt : ∀ t : KeyIndQuery S, ws.game.kind t < 2 := fun t => by rw [hKind]; exact (keyIndQueryKind t).isLt
  unfold mprimStage1; rw [simulateQ_bind, simulateQ_bind]
  refine CoupPure.bind (CoupPure.refl_mem _) fun ⟨_, snap₀⟩ _ ⟨hEq0, hMem0⟩ => ?_; cases hEq0
  have hDone : ∀ (b : Bool) (snap : RAMSnapshot R.r),
      let step := simulateQ (embedPrimOnly ℓ Pt) (evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap (ws.cAOut.encode b))
      CoupPure (fun a c => a.1 = c.1 ∧ MPrimMidEqAt MP R w n qFuel₂ ws honestIn₂ a.1 a.2 c.2)
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (step >>= fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)))
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (step >>= fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2))) := fun b snap => by
    dsimp only; simp only [simulateQ_bind]
    refine CoupPure.bind (CoupPure.refl _) fun _ _ h => ?_; cases h; simp only [simulateQ_pure]; exact CoupPure.pure ⟨rfl, rfl, rfl⟩
  suffices hLoop : ∀ (oa₁ oa₂ : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r), fuel ≤ qFuel₂ →
      eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) oa₁ oa₂ →
      AdvGameBounded ws.game fuel rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa₂) →
      RAMStage1LoopHonestResp ws R w RAMMacros.none 2 qFuel₂ n honestIn₂ PrimAnsHonest PrimAnsHonest chOK fuel rem snap →
      CoupPure (fun a b => a.1 = b.1 ∧ MPrimMidEqAt MP R w n qFuel₂ ws honestIn₂ a.1 a.2 b.2)
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimCoinStage1Loop ℓ Pt w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa₁ fuel snap))
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (mprimCoinStage1Loop ℓ Pt w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa₂ fuel snap)) from
    hLoop X_B Y_B qFuel₁ counts snap₀ hFuelLe hEqB hBnd (hHonChain x₁ hx₁ _ (support_embedPrimOnly_restrictHonest hP hSpqr _ hMem0))
  intro oa₁; induction oa₁ with
  | pure b => intro _ _ _ snap _ hEq _ _; have h := eqOnAnsAt_pure_left hEq; subst h; exact hDone b snap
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
        rcases outBits with _ | ⟨_ | _, tl⟩
        · exact False.elim hBranch
        · obtain ⟨hCanR, hLenR, hHR'⟩ := hBranch
          exact ih _ _ fuel' _ snap' (by omega)
            (hk _ (by rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff, ← hCanR]; exact hLenR)) (hBNext _) hHR'
        · obtain ⟨_, hPausedHR⟩ := hBranch; simp only [simulateQ_pure]
          exact CoupPure.pure ⟨rfl, rfl, Function.update rem kIdx (rem kIdx - 1), rfl, hPausedHR, fun resp =>
            ⟨⟨(hBNext resp).1.mono (by omega), (hBNext resp).2.1, (hBNext resp).2.2⟩, fun hShort => hk resp hShort⟩⟩

private theorem mprimStage2_honest_congr_adv [BitCodec Pt]
    {S : Setup} {ιT : Type} {T : OracleSpec ιT} {In₁ Ch In₂ Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R : TwoStageRAMTransducer) (w n qFuel₂ : ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (hGameEnc : ws.game.encQ = BitCodec.encode) (hKind : ws.game.kind = fun t => (keyIndQueryKind t).val)
    {honestIn₂ : Ch → In₂ → Prop} {ch : Ch}
    {mid₁ mid₂ : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r}
    (hMid : MPrimMidEqAt MP R w n qFuel₂ ws honestIn₂ ch mid₁ mid₂) {x₂ : In₂} (hx₂ : honestIn₂ ch x₂) :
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
    rw [handleLoop_honest_congr MP ws.game hKindLt (MPrimAnsHonest ℓ Pt MP)
      (mprimCoinHandleLoop ℓ Pt w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut)
      (fun kq snap => simulateQ (embedPrimOnly ℓ Pt) (evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK ws.game kq) snap (ws.game.encQ kq)))
      (RAMStage2PostLoopHonestResp ws R w RAMMacros.none 2 n PrimAnsHonest)
      (fun _ _ _ _ => rfl) (fun mpq _ _ _ _ ih => restrictHonest_inr_bind_congr mpq ih)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun fuel' rem' snap kq hkPos hFitQ hHR p hMem => by
        obtain ⟨hCanR, hLenR, hHR'⟩ := hHR kq ⟨ws.game.kind kq, hKindLt kq⟩ rfl hkPos (by rwa [hGameEnc]) p (support_embedPrimOnly_restrictHonest hP hSpqr _ hMem)
        exact ⟨by rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff, ← hCanR]; exact hLenR, hHR'⟩)
      _ _ qFuel₂ rem snap₁ (hEq0 (by rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff, ← hCan0]; exact hLen0)) hB0 hPostHR]

end PrivateHelpers

/-! ## §5. End-to-End Game-Advantage Bridges (`GapSigEufCma`, `GapDhWithSign`, `KemShCr`) -/

theorem shcrKeyPair_honest_and_fit {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk sk : Bytes} (hks : (pk, sk) ∈ support (sampleKemKeyGen P)) :
    ShcrIn₁Honest (pk, sk) ∧ (BitCodec.encode (pk, sk)).length ≤ ramWireMin := by
  simp only [sampleKemKeyGen, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hks
  obtain ⟨seed, -, hEq⟩ := hks; have hk := hP.kemKeyGen_valid seed
  rcases hkg : P.kemKeyGen seed with ⟨_, _⟩; rw [hkg] at hk hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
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
  set sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) ProbComp) := QueryImpl.mk fun (.sign m) => do
    let r ← liftM sampleRandom64; let sig := MP.P.sigSign sk m r; modify (m :: ·); return sig
  set ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) ProbComp) := QueryImpl.mk fun (X, Y, Z) => pure (MP.P.isValidDhTriple X Y Z)
  let chalS : QueryImpl sigAndDdhSpec (StateT (List Bytes) ProbComp) := sigImpl + ddhImpl
  let chalOrig : QueryImpl (primSpec + sigAndDdhSpec) (StateT (List Bytes) ProbComp) :=
    (QueryImpl.mk (spec := primSpec) fun q₁ => ((primBaseImpl MP.P).liftTarget (StateT (List Bytes) ProbComp)) (.inr q₁)) + chalS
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
      change (BitCodec.encode (SigQuery.sign m) ++ BitCodec.encode (MP.P.sigSign sk m r)).length ≤ _
      rw [List.length_append, encode_bytes_len, hSL]; exact Nat.add_le_add_left (by simp) _
    · change out ∈ support ((ddhImpl (X, Y, Z)).run s) at hout; dsimp only [ddhImpl] at hout
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout
      refine ⟨trivial, ?_⟩; rw [hB, shortAnsAt_sum_inr_iff]; unfold ShortAnsAt
      change (BitCodec.encode (X, Y, Z) ++ BitCodec.encode (MP.P.isValidDhTriple X Y Z)).length ≤ _
      rw [List.length_append, encode_bool_len]; exact Nat.add_le_add_left (by simp) _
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
    (mprimEval1_honest_congr_adv MP hP hSpqr R_sig w n b.q_total (keyIndKindCounts b) (sigWire (keyIndGame S)) rfl rfl hRed.res.honestResp hEqB hAdvBndG hHonPk)
  refine congrArg (· >>= _) ?_
  rw [hRunNat pk hFitPk]; dsimp only [sigAdvOf, OracleRAMTransducer.eval]
  rw [show (sigWire (keyIndGame S)).bridge.toQueryImpl = routeUnifAssoc primSpec sigAndDdhSpec from unifAssocBridge_toQueryImpl _ _]
  unfold capQ₀; rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split]
  rw [simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run MP.P) hHonOrig _ (fun j => by
    have hQ0 := hRed.res.queryCaps pk hHonPk (by dsimp [sigWire, keyIndNIO]; exact le_trans hFitPk (by unfold ramWireMin; omega)) B.1.run hAdvBnd B.2 j
    rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
    exact isQueryBoundP_mono_pred _ (fun t ht => by
      fin_cases j <;> (rcases t with _ | (_ | (_ | _)) <;> simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, sigChalPreds] at ht ⊢)) hQ0) [] trivial]
  rw [← simulateQ_routeUnifAssoc_split]; conv_lhs => rw [hSimB]
  rw [← simulateQ_stateful_routeMPrimToSigDdh_mprimEval1 MP chalS R_sig w (sigWire (keyIndGame S)) g_B pk b.q_total [],
      simulateQ_stateful_routeMPrimToSigDdh MP chalS _ [], simulateQ_stateful_routeMPrimToSigDdh MP chalS (g_nat pk) []]
  exact simulateQ_stateful_eq_of_honest (primBaseImpl_liftTarget_inl_run MP.P) hHonMP hHonTot.symm [] trivial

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
  set sigImpl : QueryImpl sigOracleSpec ProbComp := QueryImpl.mk fun (.sign m) => do let r ← sampleRandom64; return MP.P.sigSign u m r
  set ddhImpl : QueryImpl gapDhOracleSpec ProbComp := QueryImpl.mk fun (X, Y, Z) => pure (MP.P.isValidDhTriple X Y Z)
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
    (mprimEval1_honest_congr_adv MP hP hSpqr R_gdh w n b.q_total (keyIndKindCounts b) (gdhWire (keyIndGame S)) rfl rfl hRed.res.honestResp hEqB hAdvBndG hHonUV)
  have hSplitEq : ((QueryImpl.mk (spec := unifSpec) fun u0 => primBaseImpl MP.P (.inl u0)) +
      ((QueryImpl.mk (spec := primSpec) fun q₁ => primBaseImpl MP.P (.inr q₁)) + chalImpl)) =
      (QueryImpl.ofLift unifSpec ProbComp + (primImpl MP.P + chalImpl)) := by
    apply QueryImpl.ext; intro t; rcases t with _ | (_ | _) <;> rfl
  refine congrArg (· >>= _) ?_
  rw [hRunNat U V hFitUV]; dsimp only [gdhAdvOf, OracleRAMTransducer.eval]
  rw [show (gdhWire (keyIndGame S)).bridge.toQueryImpl = routeUnifAssoc primSpec sigAndDdhSpec from unifAssocBridge_toQueryImpl _ _]
  unfold capQ₀; rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, hSplitEq]
  rw [simulateQ_capQ_eq_of_restrictAnsAt _ _ _ hHonOrig _ fun j => by
    have hQ0 := hRed.res.queryCaps (U, V) hHonUV (by dsimp [gdhWire, keyIndNIO]; exact le_trans hFitUV (by unfold ramWireMin; omega)) B.1.run hAdvBnd B.2 j
    rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
    exact isQueryBoundP_mono_pred _ (fun t ht => by
      fin_cases j <;> (rcases t with _ | (_ | (_ | _)) <;> simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, gdhChalPreds] at ht ⊢)) hQ0]
  rw [← hSplitEq, ← simulateQ_routeUnifAssoc_split]; conv_lhs => rw [hSimB]
  rw [← simulateQ_stateless_routeMPrimToSigDdh_mprimEval1 MP chalImpl R_gdh w (gdhWire (keyIndGame S)) g_B (U, V) b.q_total,
      simulateQ_stateless_routeMPrimToSigDdh MP chalImpl _, simulateQ_stateless_routeMPrimToSigDdh MP chalImpl (g_nat (U, V))]
  exact simulateQ_stateless_eq_of_honest (mprimProbImpl ℓ Pt MP + chalImpl) hHonMP hHonTot.symm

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
  let ws := shcrWire (keyIndGame S)
  let shcr0 := shcrAdvOf w R_shcr (keyIndGame S) B.1.run b.q_total q_prim
  let shcrUncap : KemShCrAdv :=
    { State := RAMTransducerMid (keyIndSpec S) Bool R_shcr.r
      choosePk := fun pk sk => R_shcr.eval1Kernel w RAMMacros.none ws (fun _ => B.1.run) (pk, sk) b.q_total
      findCollision := fun mid ss ct => R_shcr.eval2Kernel w RAMMacros.none ws mid (ss, ct) b.q_total
      q_prim := q_prim }
  have hBaseEq : primBaseImpl MP.P = QueryImpl.ofLift unifSpec ProbComp + primImpl MP.P := rfl
  have hStripCap : ∀ {α : Type} (ps : Fin 1 → (unifSpec + primSpec).Domain → Bool) (Z : OracleComp (unifSpec + primSpec) α),
      (∀ t, ps 0 t = isPrimQuery₀ t) →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) Z) (fun t => isPrimQuery₀ t = true) q_prim →
      simulateQ (primBaseImpl MP.P) (capQ₀ ps ![q_prim] Z) = simulateQ (primBaseImpl MP.P) Z := fun ps Z hps hQ => by
    unfold capQ₀; rw [hBaseEq, simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (primImpl_shortAnsAt hP hSpqr) _ fun j => by
      fin_cases j; exact isQueryBoundP_mono_pred _ (fun t ht => by simpa [hps] using ht) hQ]
  have hFitNio : ∀ x : Bytes × Bytes, (BitCodec.encode x).length ≤ ramWireMin →
      (BitCodec.encode x).length ≤ keyIndNIO n := fun _ h =>
    le_trans h (by unfold ramWireMin keyIndNIO; omega)
  have hEqUncap : KemShCr MP.P shcr0 = KemShCr MP.P shcrUncap := by
    refine kemShCr_eq_of_primBaseImpl_coup MP.P shcr0 shcrUncap (fun _ m₁ m₂ => m₁ = m₂) ?_ ?_
    · intro pk sk hks; obtain ⟨_, hFitPS⟩ := shcrKeyPair_honest_and_fit hP hks
      have hQAll := hRed.res.queryCaps (pk, sk) (([] : Bytes), ([] : Bytes)) (hFitNio _ hFitPS)
        (by have hLen : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length = 2 := by decide
            change (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ keyIndNIO n
            rw [hLen]; dsimp [keyIndNIO]; omega) B.1.run hAdvBnd B.2
      rw [pqPrimAnsBudget_eq_primAnsBudget, simulateQ_bind] at hQAll
      dsimp only [shcr0, shcrAdvOf, TwoStageRAMTransducer.eval1]
      rw [show ws.bridge₁ = unifBridge primSpec from rfl, simulateQ_unifBridge_toQueryImpl,
          hStripCap _ _ (fun _ => by simp) (isQueryBoundP_mono_pred _
            (fun t ht => by cases t <;> simp [isPrimQuery₀] at ht ⊢)
            (isQueryBoundP_of_bind_left _ _ _ hQAll))]
      exact (CoupPure.of_eq rfl).mono fun _ _ h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · intro pk sk pk' st₁ st₂ _ ss ct hks hMem₂ hStEq _ hEnc; subst hStEq
      obtain ⟨_, hFitPS⟩ := shcrKeyPair_honest_and_fit hP hks
      obtain ⟨_, hFitSC⟩ := shcrEncaps_honest_and_fit hP hEnc
      have hQAll := hRed.res.queryCaps (pk, sk) (ss, ct) (hFitNio _ hFitPS) (hFitNio _ hFitSC)
        B.1.run hAdvBnd B.2
      rw [pqPrimAnsBudget_eq_primAnsBudget, simulateQ_bind] at hQAll
      have hMemAns : (pk', st₁) ∈ supportAnsAt (spec := primSpec) primAnsBudget
          (R_shcr.eval1Kernel w RAMMacros.none ws (fun _ => B.1.run) (pk, sk) b.q_total) := by
        rw [hBaseEq, ← simulateQ_evalHonestProb_restrictHonest (primImpl MP.P) (primImpl_shortAnsAt hP hSpqr)] at hMem₂
        have hSub := support_simulateQ_subset (evalHonestProb (primImpl MP.P) (primImpl_shortAnsAt hP hSpqr)) _ hMem₂
        rwa [show restrictHonest (ShortAnsAt primSpec primAnsBudget) = restrictAnsAt (spec := primSpec) primAnsBudget by apply QueryImpl.ext; intro t; cases t <;> rfl] at hSub
      have hQ2 := isQueryBoundP_of_bind_right_mem_support
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (R_shcr.eval1Kernel w RAMMacros.none ws (fun _ => B.1.run) (pk, sk) b.q_total))
        (fun p => simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) (R_shcr.eval2Kernel w RAMMacros.none ws p.2 (ss, ct) b.q_total)) _ hMemAns hQAll
      dsimp only [shcr0, shcrAdvOf, TwoStageRAMTransducer.eval2]
      rw [show ws.bridge₂ = unifBridge primSpec from rfl, simulateQ_unifBridge_toQueryImpl,
          hStripCap _ _ (fun _ => by simp) (isQueryBoundP_mono_pred _
            (fun t ht => by cases t <;> simp [isPrimQuery₀] at ht ⊢) hQ2)]
  let shcrMP_g : KemShCrAdv :=
    { State := RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R_shcr.r
      choosePk := fun pk sk => simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (mprimStage1 ℓ Pt R_shcr w ws g_B (pk, sk) b.q_total)
      findCollision := fun mid ss ct => simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (mprimStage2 ℓ Pt R_shcr w ws mid (ss, ct) b.q_total)
      q_prim := q_prim }
  let shcrMP_X : KemShCrAdv :=
    { State := Bytes × RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R_shcr.r
      choosePk := fun pk sk => (fun cs => (cs.1, (cs.1, cs.2))) <$> simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (mprimStage1 ℓ Pt R_shcr w ws X_B (pk, sk) b.q_total)
      findCollision := fun st ss ct => simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (mprimStage2 ℓ Pt R_shcr w ws st.2 (ss, ct) b.q_total)
      q_prim := q_prim }
  have hEq1 : KemShCr MP.P shcrUncap = KemShCr MP.P shcrMP_g :=
    kemShCr_eq_of_primBaseImpl_coup MP.P shcrUncap shcrMP_g (fun _ => MPrimMidRel MP)
      (fun pk sk _ => by dsimp only [shcrUncap, shcrMP_g]; rw [hSimB, simulateQ_primBaseImpl_routeMPrimToPrimBase]; exact coupPure_simMPrimCoin_mprimStage1 MP R_shcr w ws g_B (pk, sk) b.q_total)
      (fun _ _ _ _ _ _ ss ct _ _ hRel _ _ => by dsimp only [shcrUncap, shcrMP_g]; rw [simulateQ_primBaseImpl_routeMPrimToPrimBase]; exact simulateQ_simMPrimCoin_mprimStage2 MP R_shcr w ws hRel (ss, ct) b.q_total)
  have hEq2 : KemShCr MP.P shcrMP_X = KemShCr MP.P shcrMP_g :=
    kemShCr_eq_of_primBaseImpl_coup MP.P shcrMP_X shcrMP_g
      (fun _ st₁ mid₂ => MPrimMidEqAt MP R_shcr w n b.q_total ws ShcrIn₂Honest st₁.1 st₁.2 mid₂)
      (fun pk sk hks => by
        obtain ⟨hHonPS, _⟩ := shcrKeyPair_honest_and_fit hP hks; dsimp only [shcrMP_X, shcrMP_g]
        rw [simulateQ_map, simulateQ_primBaseImpl_routeMPrimToPrimBase, simulateQ_primBaseImpl_routeMPrimToPrimBase]
        have hC := coupPure_simMPrimCoin_of_honest hPt MP hP hSpqr
          (mprimStage1_honest_coup_adv MP hP hSpqr R_shcr w n b.q_total b.q_total (keyIndKindCounts b) ws rfl rfl hRed.res.honestResp le_rfl hEqB hAdvBndG hHonPS)
        simpa only [id_map] using CoupPure.map (fun cs => (cs.1, (cs.1, cs.2))) id hC (fun _ _ h => h))
      (fun _ _ _ st₁ _ _ ss ct _ _ hRel _ hEnc => by
        obtain ⟨hHonSC, _⟩ := shcrEncaps_honest_and_fit hP hEnc; dsimp only [shcrMP_X, shcrMP_g]
        rw [simulateQ_primBaseImpl_routeMPrimToPrimBase, simulateQ_primBaseImpl_routeMPrimToPrimBase]
        exact simulateQ_simMPrimCoin_eq_of_honest hPt MP hP hSpqr (mprimStage2_honest_congr_adv MP hP hSpqr R_shcr w n b.q_total ws rfl rfl hRel hHonSC))
  have hEq3 : KemShCr MP.P shcrMP_X = KemShCr MP.P shcrNat :=
    kemShCr_eq_of_primBaseImpl_coup MP.P shcrMP_X shcrNat
      (fun _ st₁ st₂ => ∃ pk sk, ShcrIn₁Honest (pk, sk) ∧ (BitCodec.encode (pk, sk)).length ≤ ramWireMin ∧ RelMach st₁.2 st₂)
      (fun pk sk hks => by
        obtain ⟨hHonPS, hFitPS⟩ := shcrKeyPair_honest_and_fit hP hks; dsimp only [shcrMP_X]
        rw [hChooseEq pk sk hFitPS, show (fun cs : Bytes × shcrNat.State => (cs.1, cs.2)) = id by funext ⟨_, _⟩; rfl,
            id_map, simulateQ_map, simulateQ_primBaseImpl_routeMPrimToPrimBase, simulateQ_primBaseImpl_routeMPrimToPrimBase]
        have hC := coupPure_simMPrimCoin_of_honest hPt MP hP hSpqr (hStage1Mach (pk, sk) hHonPS hFitPS)
        simpa only [id_map] using CoupPure.map (fun cs => (cs.1, (cs.1, cs.2))) id hC (fun _ _ ⟨h1, h2⟩ => ⟨h1, pk, sk, hHonPS, hFitPS, h2⟩))
      (fun _ _ pk' st₁ st₂ _ ss ct _ _ ⟨pk₀, sk₀, hHonPS, hFitPS, hRelM⟩ _ hEnc => by
        obtain ⟨hHonSC, hFitSC⟩ := shcrEncaps_honest_and_fit hP hEnc; dsimp only [shcrMP_X]
        rw [hFindEq st₂ ss ct hFitSC, simulateQ_primBaseImpl_routeMPrimToPrimBase, simulateQ_primBaseImpl_routeMPrimToPrimBase]
        exact simulateQ_simMPrimCoin_eq_of_honest hPt MP hP hSpqr (hStage2Mach (pk₀, sk₀) pk' st₁.2 st₂ (ss, ct) hHonPS hFitPS hHonSC hFitSC hRelM))
  rw [hEqUncap, hEq1, ← hEq2, hEq3]

end Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting
