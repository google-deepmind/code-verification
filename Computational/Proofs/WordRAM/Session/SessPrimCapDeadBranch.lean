/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap  -- proof-setup: allow-public-import sessAllPrimCap and ShortAnsNonemptyAt appear in public signatures
public import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness  -- proof-setup: allow-public-import AnswersFitAt appears in public signatures
import Computational.Proofs.WordRAM.Abstract.NonVacuityWitness
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness

/-!
# Dead-Branch Bridges for the `sessAllPrimCap` Primitive Guard

**Not trusted.** Proof-only companion to the post-link `sessAllPrimCap` target guard:

1. **Budgets.** `sessPrimAllCapBudget ℓ pq := min (sessAllPrimCap ℓ pq.1) (sessPrimAnsBudget ℓ pq)`
   on `sessPrimSpec ℓ Pt` and `mprimAllCapBudget ℓ := ansBudgetSum primAnsBudget
   (sessPrimAllCapBudget ℓ)` on `MPrimGA ℓ Pt`, both below `sessAllPrimCap` and the headline
   budgets, with unconditional `ShortAnsNonemptyAt` witnesses (all `ℓ`).
2. **Answer fit.** Every `sessPrimImpl` answer fits `sessPrimAllCapBudget ℓ` (all `ℓ`), and every
   `primImpl + sessPrimImpl` answer fits `mprimAllCapBudget ℓ`.
3. **Dead-branch `eqOnAnsAt` transport.** Agreement on all paths whose primitive answers fit the
   cap transports through `simSessAdv` / `simMPrimAdv` (to agreement on the challenger) and through
   `simSessCoin` / `simMPrimCoin` (to equality), so a guard that halts once a primitive answer
   exceeds `sessAllPrimCap` changes no reachable branch. Corollaries at the plain
   `fun pq => sessAllPrimCap ℓ pq.1` budget follow by `eqOnAnsAt` monotonicity.
4. **Abort-query bounds.** `sessPrimAnsBudget_le` / `mprimAnsBudget_le` and
   `abortQuery_fits_and_io_le` (word fit, address fit, and I/O word count of the abort query).
5. **Closed witnesses** over `X25519Pt` at `ℓ ∈ {1024, 999999}`, `q = 138`: regime A (`w = 64`,
   `n = 2 ^ 20`) and regime B (`w = 192`, `n = 2 ^ 130`, including `RAMWidthOK` at
   `16 * sessionTimeH`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow ansBudgetSum eqOnAnsAt linkOverhead
  restrictAnsAt specAnsAt wordsFor)
open MainSecurity.RAMBound (ramTime ramTimeK ramQueryIOK ramTime0)
open SignalPqxdh (CryptoWellFormedPrimitivesδ primImpl primSpec)
open SignalPqxdh.Security.Abstract (SpqrOutBounded primAnsBudget)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessPrimBundle
  mprimAnsBudget sessPrimAnsBudget sessionAnsSlack sessionGameAnsBound sessionIOBound sessionTimeH
  simMPrimAdv simMPrimCoin simSessAdv simSessCoin)
open SessionPrim (SessPrimQuery sessPrimImpl sessPrimSpec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt answersFitAt_sum
  primImpl_shortAnsAt sessPrimImpl_shortAnsAt shortAnsAt_sessPrimSigma_iff shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (shortAnsNonemptyAt_primSpec
  shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (sessPrimDefault_ans_bits_le)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap sessAllPrimCap_ge_1024
  sessPrimImpl_ans_bits_le_allCap)

namespace Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch

/-! ## 1. `min`-Based Primitive Answer Budgets -/

/-- Per-query `sessPrimSpec ℓ Pt` answer budget `min (sessAllPrimCap ℓ pq.1) (sessPrimAnsBudget ℓ pq)`. -/
@[expose] def sessPrimAllCapBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (pq : (sessPrimSpec ℓ Pt).Domain) : ℕ :=
  min (sessAllPrimCap ℓ pq.1) (sessPrimAnsBudget ℓ pq)

/-- Per-query `MPrimGA ℓ Pt` answer budget (`primAnsBudget` on `primSpec`,
`sessPrimAllCapBudget ℓ` on `sessPrimSpec ℓ Pt`). -/
@[expose] def mprimAllCapBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt] : (MPrimGA ℓ Pt).Domain → ℕ :=
  ansBudgetSum primAnsBudget (sessPrimAllCapBudget ℓ)

theorem sessPrimAllCapBudget_le_allCap (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (pq : (sessPrimSpec ℓ Pt).Domain) :
    sessPrimAllCapBudget ℓ pq ≤ sessAllPrimCap ℓ pq.1 :=
  Nat.min_le_left _ _

theorem sessPrimAllCapBudget_le_sessPrimAnsBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (pq : (sessPrimSpec ℓ Pt).Domain) :
    sessPrimAllCapBudget ℓ pq ≤ sessPrimAnsBudget ℓ pq :=
  Nat.min_le_right _ _

theorem mprimAllCapBudget_le_mprimAnsBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (pq : (MPrimGA ℓ Pt).Domain) :
    mprimAllCapBudget ℓ pq ≤ mprimAnsBudget ℓ pq := by
  rcases pq with q | q
  · exact le_refl _
  · exact sessPrimAllCapBudget_le_sessPrimAnsBudget ℓ q

private theorem sessPrimAnsBudget_ge_1024 (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (pq : SessPrimQuery ℓ Pt) : 1024 ≤ sessPrimAnsBudget ℓ pq := by
  unfold sessPrimAnsBudget
  split <;> omega

theorem shortAnsNonemptyAt_sessPrimAllCapBudget {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) := by
  rintro ⟨o, x⟩
  refine ⟨default, ?_⟩
  unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
  have hEq : BitCodec.encode (⟨⟨o, x⟩, (default : (sessPrimSpec ℓ Pt).Range ⟨o, x⟩)⟩ :
      Σ q' : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q') =
      BitCodec.encode (⟨o, x⟩ : (sessPrimSpec ℓ Pt).Domain) ++
        (SessionPrim.instBitCodecSessCod ℓ Pt o).encode default := rfl
  rw [hEq, List.length_append]
  have hdef := sessPrimDefault_ans_bits_le ℓ Pt hPt o
  have h1 := sessAllPrimCap_ge_1024 ℓ o
  have h2 := sessPrimAnsBudget_ge_1024 ℓ (Pt := Pt) ⟨o, x⟩
  have hle : ((SessionPrim.instBitCodecSessCod ℓ Pt o).encode default).length ≤
      sessPrimAllCapBudget ℓ ⟨o, x⟩ := by
    unfold sessPrimAllCapBudget
    dsimp only
    exact le_min (by omega) (by omega)
  dsimp only [BitCodec.encode] at hle ⊢
  omega

theorem shortAnsNonemptyAt_mprimAllCapBudget {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) :=
  shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec (shortAnsNonemptyAt_sessPrimAllCapBudget hPt)

/-! ## 2. Answer Fit at the `min` Budgets -/

theorem sessPrimImpl_shortAnsAt_allCapBudget {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : CryptoGames.LibsignalSession.Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes) (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (decT : CryptoGames.LibsignalSession.PublicKey → Option Pt) (lam : Pt) :
    AnswersFitAt (sessPrimAllCapBudget ℓ) (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam) := by
  intro q a ha
  rw [shortAnsAt_sessPrimSigma_iff]
  have h1 := sessPrimImpl_ans_bits_le_allCap hPt C K Dh encPt encT decT lam q a ha
  have h2 := (shortAnsAt_sessPrimSigma_iff ℓ (sessPrimAnsBudget ℓ) q a).1
    (sessPrimImpl_shortAnsAt ℓ Pt hPt C K Dh encPt encT decT lam q a ha)
  unfold sessPrimAllCapBudget
  exact le_min h1 h2

theorem mprim_shortAnsAt_allCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    AnswersFitAt (mprimAllCapBudget ℓ)
      (primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) :=
  answersFitAt_sum (primImpl_shortAnsAt hP hSpqr)
    (sessPrimImpl_shortAnsAt_allCapBudget hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
      MP.sP.decT MP.sP.lam)

/-! ## 3. Generic Primitive-Simulation `eqOnAnsAt` Transport -/

section Transport

variable {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- Answer `G` queries by `impl`; forward coins and `W` queries unchanged. -/
@[expose] def simPrimAdvOf (impl : QueryImpl G ProbComp) (W : OracleSpec ιW) :
    QueryImpl (unifSpec + (G + W)) (OracleComp (unifSpec + W))
  | .inl u => (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (unifSpec u))
  | .inr (.inl p) => liftM (impl p)
  | .inr (.inr t) => (query (spec := unifSpec + W) (.inr t) : OracleComp (unifSpec + W) (W t))

private theorem probComp_support_nonempty' {α : Type} (m : ProbComp α) : (support m).Nonempty := by
  induction m using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind u mx ih =>
      obtain ⟨a, ha⟩ := ih 0
      exact ⟨a, (mem_support_bind_iff _ _ _).2 ⟨0, by simp, ha⟩⟩

private noncomputable def liftProbSub {α : Type} (c : ProbComp α) (P : α → Prop)
    (h : ∀ a ∈ support c, P a) : ProbComp { a : α // P a } :=
  letI := Classical.decPred P
  have hne : (support c).Nonempty := probComp_support_nonempty' c
  let a₀ : α := Classical.choose hne
  let dflt : { a : α // P a } := ⟨a₀, h a₀ (Classical.choose_spec hne)⟩
  (fun a => if ha : P a then ⟨a, ha⟩ else dflt) <$> c

private theorem map_val_liftProbSub {α : Type} (c : ProbComp α) (P : α → Prop)
    (h : ∀ a ∈ support c, P a) :
    Subtype.val <$> liftProbSub c P h = c := by
  unfold liftProbSub
  rw [Functor.map_map, map_eq_bind_pure_comp]
  conv_rhs => rw [← bind_pure c]
  refine OracleComp.bind_congr_of_forall_mem_support c fun a ha => ?_
  dsimp only [Function.comp]
  simp only [h a ha, ↓reduceDIte]

private noncomputable def simPrimSubAt (impl : QueryImpl G ProbComp) (bP : G.Domain → ℕ)
    (ansB : W.Domain → ℕ) (hFit : AnswersFitAt bP impl) :
    QueryImpl (unifSpec + specAnsAt (G + W) (ansBudgetSum bP ansB))
      (OracleComp (unifSpec + specAnsAt W ansB))
  | .inl u => (query (spec := unifSpec + specAnsAt W ansB) (.inl u) :
      OracleComp (unifSpec + specAnsAt W ansB) (unifSpec.Range u))
  | .inr (.inl p) => do
      let u ← liftM (liftProbSub (impl p) (fun a => MainSecurity.ShortAnsAt G bP p a)
        (fun a ha => hFit p a ha))
      pure ⟨u.1, (shortAnsAt_sum_inl_iff G W bP ansB p u.1).2 u.2⟩
  | .inr (.inr wq) => do
      let u ← (query (spec := unifSpec + specAnsAt W ansB) (.inr wq) :
        OracleComp (unifSpec + specAnsAt W ansB) ((specAnsAt W ansB).Range wq))
      pure ⟨u.1, (shortAnsAt_sum_inr_iff G W bP ansB wq u.1).2 u.2⟩

private theorem simulateQ_restrictAnsAt_simPrimAdvOf (impl : QueryImpl G ProbComp)
    (bP : G.Domain → ℕ) (ansB : W.Domain → ℕ) (hFit : AnswersFitAt bP impl)
    {α : Type} (X : OracleComp (unifSpec + (G + W)) α) :
    simulateQ (restrictAnsAt (spec := W) ansB) (simulateQ (simPrimAdvOf impl W) X) =
      simulateQ (simPrimSubAt impl bP ansB hFit)
        (simulateQ (restrictAnsAt (spec := G + W) (ansBudgetSum bP ansB)) X) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine congrArg (fun impl => simulateQ impl X) (funext fun q => ?_)
  have liftR : ∀ {β} (c : ProbComp β),
      simulateQ (restrictAnsAt (spec := W) ansB) (liftM c : OracleComp (unifSpec + W) β) =
        liftM c := by
    intro β c
    induction c using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u mx ih =>
        change simulateQ (restrictAnsAt (spec := W) ansB)
            ((liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) _) >>=
              fun v => (liftM (mx v) : OracleComp (unifSpec + W) β)) =
          (liftM ((unifSpec + specAnsAt W ansB).query (.inl u)) :
            OracleComp (unifSpec + specAnsAt W ansB) _) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + specAnsAt W ansB) β)
        rw [simulateQ_bind, simulateQ_spec_query]
        exact congrArg _ (funext ih)
  have liftMap : ∀ {α' β'} (f : α' → β') (d : ProbComp α'),
      f <$> (liftM d : OracleComp (unifSpec + specAnsAt W ansB) α') =
        liftM (f <$> d) := by
    intro α' β' f d
    induction d using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u mx ih =>
        change f <$> ((liftM ((unifSpec + specAnsAt W ansB).query (.inl u)) :
            OracleComp (unifSpec + specAnsAt W ansB) _) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + specAnsAt W ansB) α')) =
          (liftM ((unifSpec + specAnsAt W ansB).query (.inl u)) :
            OracleComp (unifSpec + specAnsAt W ansB) _) >>=
            fun v => (liftM (f <$> mx v) : OracleComp (unifSpec + specAnsAt W ansB) β')
        rw [map_bind]
        exact congrArg _ (funext ih)
  rcases q with u | (p | wq)
  · rfl
  · dsimp only [QueryImpl.compose, restrictAnsAt, simPrimAdvOf, simPrimSubAt]
    rw [liftR (impl p), simulateQ_map]
    change _ = Subtype.val <$> simulateQ (simPrimSubAt impl bP ansB hFit)
      (liftM ((unifSpec + specAnsAt (G + W) (ansBudgetSum bP ansB)).query (.inr (.inl p))))
    rw [simulateQ_spec_query]
    change _ = Subtype.val <$> (liftM (liftProbSub (impl p) _ _) >>= fun u =>
      pure (⟨u.1, _⟩ : (specAnsAt (G + W) (ansBudgetSum bP ansB)).Range (Sum.inl p)))
    rw [map_bind]
    simp only [map_pure]
    change _ = (liftM (liftProbSub (impl p) _ _) :
      OracleComp (unifSpec + specAnsAt W ansB) _) >>= pure ∘ Subtype.val
    rw [← map_eq_bind_pure_comp, liftMap, map_val_liftProbSub]
  · dsimp only [QueryImpl.compose, restrictAnsAt, simPrimAdvOf, simPrimSubAt]
    change simulateQ (restrictAnsAt (spec := W) ansB) (liftM ((unifSpec + W).query (.inr wq))) =
      simulateQ (simPrimSubAt impl bP ansB hFit) (Subtype.val <$>
        liftM ((unifSpec + specAnsAt (G + W) (ansBudgetSum bP ansB)).query (.inr (.inr wq))))
    rw [simulateQ_spec_query, simulateQ_map, simulateQ_spec_query]
    dsimp only [restrictAnsAt, simPrimSubAt]
    rw [map_bind, map_eq_bind_pure_comp]
    simp only [map_pure]
    rfl

/-- **Generic dead-branch transport**: agreement on all `(ansBudgetSum bP ansB)`-fitting paths
transports through `simPrimAdvOf impl W` whenever every `impl` answer fits `bP`. -/
theorem eqOnAnsAt_simPrimAdvOf (impl : QueryImpl G ProbComp) (bP : G.Domain → ℕ)
    (ansB : W.Domain → ℕ) (hFit : AnswersFitAt bP impl)
    {α : Type} {X Y : OracleComp (unifSpec + (G + W)) α}
    (hEq : eqOnAnsAt (spec := G + W) (ansBudgetSum bP ansB) X Y) :
    eqOnAnsAt (spec := W) ansB
      (simulateQ (simPrimAdvOf impl W) X) (simulateQ (simPrimAdvOf impl W) Y) := by
  unfold eqOnAnsAt at hEq ⊢
  rw [simulateQ_restrictAnsAt_simPrimAdvOf impl bP ansB hFit X,
    simulateQ_restrictAnsAt_simPrimAdvOf impl bP ansB hFit Y, hEq]

private theorem simulateQ_oq {ι : Type} {spec : OracleSpec ι}
    {M : Type → Type} [Monad M] [LawfulMonad M]
    (impl : QueryImpl spec M) (t : spec.Domain) :
    simulateQ impl (query (spec := spec) t) = impl t :=
  simulateQ_spec_query impl t

/-- `eqOnAnsAt` is antitone in the budget: agreement on all paths fitting a larger budget implies
agreement on all paths fitting a smaller one. -/
theorem eqOnAnsAt_mono {ι : Type} {V : OracleSpec ι}
    [BitCodec V.Domain] [BitCodec (Σ q : V.Domain, V.Range q)]
    {ans₁ ans₂ : V.Domain → ℕ} (hle : ∀ q, ans₁ q ≤ ans₂ q)
    {α : Type} {X Y : OracleComp (unifSpec + V) α}
    (h : eqOnAnsAt (spec := V) ans₂ X Y) :
    eqOnAnsAt (spec := V) ans₁ X Y := by
  have hImp : ∀ q (a : V.Range q), MainSecurity.ShortAnsAt V ans₁ q a →
      MainSecurity.ShortAnsAt V ans₂ q a := by
    intro q a ha
    unfold MainSecurity.ShortAnsAt at ha ⊢
    exact le_trans ha (Nat.add_le_add_left (hle q) _)
  let narrow : QueryImpl (unifSpec + specAnsAt V ans₂) (OracleComp (unifSpec + specAnsAt V ans₁)) :=
    fun t => match t with
      | .inl u => (OracleSpec.query (spec := unifSpec + specAnsAt V ans₁) (.inl u) :
          OracleComp (unifSpec + specAnsAt V ans₁) (unifSpec.Range u))
      | .inr q =>
          (fun s : { a : V.Range q // MainSecurity.ShortAnsAt V ans₁ q a } =>
            (⟨s.1, hImp q s.1 s.2⟩ : { a : V.Range q // MainSecurity.ShortAnsAt V ans₂ q a })) <$>
            (OracleSpec.query (spec := unifSpec + specAnsAt V ans₁) (.inr q) :
              OracleComp (unifSpec + specAnsAt V ans₁)
                { a : V.Range q // MainSecurity.ShortAnsAt V ans₁ q a })
  have hFac : ∀ Z : OracleComp (unifSpec + V) α,
      simulateQ narrow (simulateQ (restrictAnsAt (spec := V) ans₂) Z) =
        simulateQ (restrictAnsAt (spec := V) ans₁) Z := by
    intro Z
    induction Z using OracleComp.inductionOn with
    | pure a => simp
    | query_bind t mx ih =>
        rcases t with u | q
        · rw [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
              simulateQ_bind, simulateQ_oq,
              simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          exact bind_congr fun v => ih v
        · rw [simulateQ_bind, simulateQ_spec_query]
          dsimp only [restrictAnsAt]
          rw [map_eq_bind_pure_comp, bind_assoc]
          simp only [Function.comp_apply, pure_bind]
          rw [simulateQ_bind, simulateQ_oq]
          dsimp only [narrow]
          rw [map_eq_bind_pure_comp, bind_assoc]
          simp only [Function.comp_apply, pure_bind]
          rw [simulateQ_bind, simulateQ_spec_query]
          dsimp only [restrictAnsAt]
          rw [map_eq_bind_pure_comp, bind_assoc]
          simp only [Function.comp_apply, pure_bind]
          exact bind_congr fun s => ih s.1
  unfold eqOnAnsAt at h ⊢
  rw [← hFac X, ← hFac Y, h]

end Transport

/-! ## 4. `simSessAdv` / `simSessCoin` / `simMPrimAdv` / `simMPrimCoin` Dead-Branch Bridges -/

section Bridges

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
  [Inhabited Pt]

omit [BitCodec Pt] [Inhabited Pt] in
theorem simSessAdv_eq_simPrimAdvOf (sP : SessPrimBundle ℓ Pt) {ιW : Type} (W : OracleSpec ιW) :
    simSessAdv ℓ Pt sP W =
      simPrimAdvOf (sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam) W := by
  funext q
  rcases q with u | p | t <;> rfl

omit [BitCodec Pt] [Inhabited Pt] in
theorem simMPrimAdv_eq_simPrimAdvOf (MP : ModelPrimBundle ℓ Pt) {ιW : Type} (W : OracleSpec ιW) :
    simMPrimAdv ℓ Pt MP W =
      simPrimAdvOf (primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) W := by
  funext q
  rcases q with u | (p | p) | t <;> rfl

omit [BitCodec Pt] [Inhabited Pt] in
theorem simSessCoin_eq_ofLift_add (sP : SessPrimBundle ℓ Pt) :
    simSessCoin ℓ Pt sP =
      QueryImpl.ofLift unifSpec ProbComp +
        sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam := by
  funext q
  rcases q with u | p <;> rfl

omit [BitCodec Pt] [Inhabited Pt] in
theorem simMPrimCoin_eq_ofLift_add (MP : ModelPrimBundle ℓ Pt) :
    simMPrimCoin ℓ Pt MP =
      QueryImpl.ofLift unifSpec ProbComp +
        (primImpl MP.P +
          sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) := by
  funext q
  rcases q with u | p | p <;> rfl

omit [Inhabited Pt] in
/-- **Dead-branch transport through `simSessAdv`** at `sessPrimAllCapBudget ℓ` (all `ℓ`). -/
theorem simSessAdv_eqOnAnsAt_of_allCap (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (bChal : W.Domain → ℕ)
    {α : Type} {X Y : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α}
    (hEq : eqOnAnsAt (spec := sessPrimSpec ℓ Pt + W)
      (ansBudgetSum (sessPrimAllCapBudget ℓ) bChal) X Y) :
    eqOnAnsAt (spec := W) bChal
      (simulateQ (simSessAdv ℓ Pt sP W) X) (simulateQ (simSessAdv ℓ Pt sP W) Y) := by
  rw [simSessAdv_eq_simPrimAdvOf]
  exact eqOnAnsAt_simPrimAdvOf _ (sessPrimAllCapBudget ℓ) bChal
    (sessPrimImpl_shortAnsAt_allCapBudget hPt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam) hEq

omit [Inhabited Pt] in
/-- **Dead-branch equality through `simSessCoin`** at `sessPrimAllCapBudget ℓ` (all `ℓ`). -/
theorem simSessCoin_eq_of_eqOnAnsAt_allCap (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) {α : Type} {X Y : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α}
    (hEq : eqOnAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) X Y) :
    simulateQ (simSessCoin ℓ Pt sP) X = simulateQ (simSessCoin ℓ Pt sP) Y := by
  rw [simSessCoin_eq_ofLift_add]
  exact Computational.Proofs.WordRAM.Abstract.NonVacuityWitness.simulateQ_eq_of_eqOnAnsAt
    (fun q a ha => sessPrimImpl_shortAnsAt_allCapBudget hPt sP.C sP.K sP.Dh sP.encPt sP.encT
      sP.decT sP.lam q a ha) hEq

omit [Inhabited Pt] in
/-- **Dead-branch transport through `simMPrimAdv`** at `mprimAllCapBudget ℓ` (all `ℓ`). -/
theorem simMPrimAdv_eqOnAnsAt_of_allCap (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (bChal : W.Domain → ℕ)
    {α : Type} {X Y : OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) α}
    (hEq : eqOnAnsAt (spec := MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAllCapBudget ℓ) bChal) X Y) :
    eqOnAnsAt (spec := W) bChal
      (simulateQ (simMPrimAdv ℓ Pt MP W) X) (simulateQ (simMPrimAdv ℓ Pt MP W) Y) := by
  rw [simMPrimAdv_eq_simPrimAdvOf]
  exact eqOnAnsAt_simPrimAdvOf _ (mprimAllCapBudget ℓ) bChal
    (mprim_shortAnsAt_allCap hPt MP hP hSpqr) hEq

omit [Inhabited Pt] in
/-- **Dead-branch equality through `simMPrimCoin`** at `mprimAllCapBudget ℓ` (all `ℓ`). -/
theorem simMPrimCoin_eq_of_eqOnAnsAt_allCap (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {α : Type} {X Y : OracleComp (unifSpec + MPrimGA ℓ Pt) α}
    (hEq : eqOnAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) X Y) :
    simulateQ (simMPrimCoin ℓ Pt MP) X = simulateQ (simMPrimCoin ℓ Pt MP) Y := by
  rw [simMPrimCoin_eq_ofLift_add]
  exact Computational.Proofs.WordRAM.Abstract.NonVacuityWitness.simulateQ_eq_of_eqOnAnsAt
    (fun q a ha => mprim_shortAnsAt_allCap hPt MP hP hSpqr q a ha) hEq

/-! ### 4.1 Corollaries at the plain `sessAllPrimCap` Budget -/

end Bridges

/-! ## 5. Abort-Query Bounds -/

theorem sessPrimAnsBudget_le (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (pq : SessPrimQuery ℓ Pt) :
    sessPrimAnsBudget ℓ pq ≤ 2 * (BitCodec.encode pq).length + 9 * ℓ + 2 ^ 23 := by
  unfold sessPrimAnsBudget
  split <;> omega

theorem mprimAnsBudget_le (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (pq : (MPrimGA ℓ Pt).Domain) :
    mprimAnsBudget ℓ pq ≤ 2 * (BitCodec.encode pq).length + 9 * ℓ + 2 ^ 23 := by
  rcases pq with q | q
  · have hlen : (BitCodec.encode (Sum.inl q : (MPrimGA ℓ Pt).Domain)).length =
        1 + (BitCodec.encode q).length :=
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len q
    change primAnsBudget q ≤ _
    rw [hlen]
    unfold primAnsBudget
    split <;> omega
  · have hlen : (BitCodec.encode (Sum.inr q : (MPrimGA ℓ Pt).Domain)).length =
        1 + (BitCodec.encode q).length :=
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len q
    change sessPrimAnsBudget ℓ q ≤ _
    rw [hlen]
    have := sessPrimAnsBudget_le ℓ q
    omega

private theorem wordsFor_le_succ (w x : ℕ) : wordsFor w x ≤ x + 1 := by
  unfold wordsFor
  split_ifs with h
  · omega
  · apply Nat.div_le_of_le_mul
    have : x ≤ w * x := Nat.le_mul_of_pos_left x (by omega)
    rw [Nat.mul_succ]
    omega

private theorem lt_two_pow_of_ramWidthOK {w T n : ℕ} (hW : RAMWidthOK w T n) :
    (T + n + 1) * (w + 1) < 2 ^ w := by
  unfold RAMWidthOK at hW
  exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _)
    (Nat.pow_le_pow_right (by norm_num) hW)

/-- **Abort-query fit (generic time budget)**: under `RAMWidthOK w T nIO` with
`2 ^ 17 * ((qInst + 3) * (nIO + 1)) ≤ T`, an abort query of `≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3) + 4`
bits with answer budget `2 * qLen + 9 * ℓ + 2 ^ 23 + 4` fits one word, its output address range
fits, and its word-level I/O stays below `64 * ((qInst + 3) * (nIO + 1)) + 2 ^ 31 * (q + 3)`. -/
theorem abortQuery_fits_core {w T nIO ℓ q qInst qLen outAddr : ℕ}
    (hw : 64 ≤ w) (hq : q ≤ qInst) (hIO : 2 ^ 28 + 18 * ℓ ≤ nIO)
    (hT : 2 ^ 17 * ((qInst + 3) * (nIO + 1)) ≤ T) (hW : RAMWidthOK w T nIO)
    (hOut : outAddr < 15 * 2 ^ (w - 4))
    (hLen : qLen ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3) + 4) :
    Fits w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4) ∧
    Fits w (outAddr + wordsFor w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4)) ∧
    1 + wordsFor w qLen + wordsFor w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4) + 256 ≤
      64 * ((qInst + 3) * (nIO + 1)) + 2 ^ 31 * (q + 3) := by
  have hpow := lt_two_pow_of_ramWidthOK hW
  have h65 : (T + nIO + 1) * 65 ≤ (T + nIO + 1) * (w + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h16 : 2 ^ w = 2 ^ (w - 4) * 2 ^ 4 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 4 ≤ w)]
  have hX1 : 3 * (nIO + 1) ≤ (qInst + 3) * (nIO + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hX2 : (q + 3) * 2 ^ 28 ≤ (qInst + 3) * (nIO + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hw1 := wordsFor_le_succ w qLen
  have hw2 := wordsFor_le_succ w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4)
  unfold Fits
  generalize (qInst + 3) * (nIO + 1) = X at hT hX1 hX2 ⊢
  generalize 2 ^ w = P at hpow h16 ⊢
  generalize 2 ^ (w - 4) = P4 at hOut h16
  generalize wordsFor w qLen = A at hw1 ⊢
  generalize wordsFor w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4) = B at hw2 ⊢
  norm_num at hT hX2 hLen hIO h16 ⊢
  refine ⟨by omega, by omega, by omega⟩

theorem sessionIOBound_ge (ℓ qep n : ℕ) : 2 ^ 28 + 18 * ℓ ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
  omega

section Witnesses

private theorem log2_139 : Nat.log 2 139 = 7 :=
  (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).2 ⟨by decide, by decide⟩

private theorem log2_138 : Nat.log 2 138 = 7 :=
  (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).2 ⟨by decide, by decide⟩

theorem x25519Pt_encode_le_512' : ∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512 := by
  obtain ⟨k, hk, h⟩ := x25519Pt_fixed_width_le_512
  intro p
  rw [h p]
  exact hk

private theorem sessionIOBound_138_eq (ℓ n : ℕ) :
    sessionIOBound ℓ 138 n = n + (18 * ℓ + 2 ^ 28 + 64 * (7 + 1)) + 2 ^ 23 := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
  rw [show 138 + 1 = 139 from rfl, log2_139]

/-- Closed abort-query conclusion at `(w, ℓ, qep = q = qInst = 138, n)` from `RAMWidthOK` at the
bare linking budget `2 ^ 17 * (141 * (nIO + 1))`. -/
private theorem abort_closed {w ℓ n : ℕ} (hw : 64 ≤ w)
    (hW : RAMWidthOK w (2 ^ 17 * ((138 + 3) * (sessionIOBound ℓ 138 n + 1)))
      (sessionIOBound ℓ 138 n)) :
    let qLen := 8 * sessionIOBound ℓ 138 n + 256 * ℓ + 2 ^ 29 * (138 + 3) + 4
    let outAddr := 15 * 2 ^ (w - 4) - 1
    Fits w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4) ∧
    Fits w (outAddr + wordsFor w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4)) ∧
    1 + wordsFor w qLen + wordsFor w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4) + 256 ≤
      64 * ((138 + 3) * (sessionIOBound ℓ 138 n + 1)) + 2 ^ 31 * (138 + 3) := by
  intro qLen outAddr
  have hpos : 0 < 2 ^ (w - 4) := Nat.pow_pos (by norm_num)
  exact abortQuery_fits_core hw (le_refl 138) (sessionIOBound_ge ℓ 138 n) (le_refl _) hW
    (by omega) (le_refl _)

private theorem ramWidthOK_link_closed (w ℓ n : ℕ)
    (h : (2 ^ 17 * ((138 + 3) * (n + (18 * ℓ + 2 ^ 28 + 64 * (7 + 1)) + 2 ^ 23 + 1)) +
      (n + (18 * ℓ + 2 ^ 28 + 64 * (7 + 1)) + 2 ^ 23) + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w (2 ^ 17 * ((138 + 3) * (sessionIOBound ℓ 138 n + 1))) (sessionIOBound ℓ 138 n) := by
  unfold RAMWidthOK
  rw [sessionIOBound_138_eq]
  have hne : (2 ^ 17 * ((138 + 3) * (n + (18 * ℓ + 2 ^ 28 + 64 * (7 + 1)) + 2 ^ 23 + 1)) +
      (n + (18 * ℓ + 2 ^ 28 + 64 * (7 + 1)) + 2 ^ 23) + 1) * (w + 1) ≠ 0 := by positivity
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hne h)

/-- **Regime A (`w = 64, n = 2 ^ 20, ℓ = 1024, q = 138`) closed witness**: `hPt` on `X25519Pt`,
unconditional `ShortAnsNonemptyAt` at both `min` budgets, `RAMWordWindow 64`, and the abort-query
conclusion at the extremal `qLen` / `outAddr`. -/
theorem sessPrimCapDeadBranch_regimeA_witness :
    let w := 64
    let ℓ := 1024
    let n := 2 ^ 20
    let qLen := 8 * sessionIOBound ℓ 138 n + 256 * ℓ + 2 ^ 29 * (138 + 3) + 4
    let outAddr := 15 * 2 ^ (w - 4) - 1
    (∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512) ∧
    ShortAnsNonemptyAt (sessPrimSpec ℓ X25519Pt) (sessPrimAllCapBudget ℓ) ∧
    ShortAnsNonemptyAt (MPrimGA ℓ X25519Pt) (mprimAllCapBudget ℓ) ∧
    RAMWordWindow w ∧
    Fits w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4) ∧
    Fits w (outAddr + wordsFor w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4)) ∧
    1 + wordsFor w qLen + wordsFor w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4) + 256 ≤
      64 * ((138 + 3) * (sessionIOBound ℓ 138 n + 1)) + 2 ^ 31 * (138 + 3) := by
  intro w ℓ n qLen outAddr
  exact ⟨x25519Pt_encode_le_512', shortAnsNonemptyAt_sessPrimAllCapBudget x25519Pt_encode_le_512',
    shortAnsNonemptyAt_mprimAllCapBudget x25519Pt_encode_le_512', ⟨by decide, by decide⟩,
    abort_closed (by decide) (ramWidthOK_link_closed 64 1024 (2 ^ 20) (by decide))⟩

private theorem sessionCostSum_138_eq (ℓ : ℕ) :
    CryptoVerification.E2E.Abstract.sessionCostSum ℓ 138 138 =
      2 ^ 12 * 141 ^ 2 * (25000 + (7 + 1)) +
        (2 ^ 24 * 141 + 2 ^ 10 * 141 ^ 2 + 2 ^ 12 * 141 * (7 + 1)) +
        min (2 ^ 12 * 141 ^ 2 * (25000 + (7 + 1)))
          (2 ^ 14 * 141 ^ 2 + 2 ^ 15 * 141 * (25000 + (7 + 1))) +
        min (2 ^ 10 * 139 ^ 2 + 2 ^ 9 * 25000 * 139 + 2 ^ 8 * 139 * (7 + 1))
          (139 * (64 * (ℓ + 512) + 64 * (7 + 1) + 64 * (7 + 1) + 2 ^ 9 * 25000)) +
        16 * 140 := by
  unfold CryptoVerification.E2E.Abstract.sessionCostSum
    CryptoVerification.E2E.Abstract.fsRatchetCostBudgetA
    CryptoVerification.E2E.Abstract.ratchetCostBudgetA
    CryptoVerification.E2E.Abstract.ratchetFsAdapterBudgetA
    CryptoVerification.E2E.Abstract.spkHopBudgetA
    CryptoVerification.E2E.Abstract.spkLeakRedUBudgetA
    CryptoGames.LibsignalSession.maxForwardJumps
  rw [show 138 + 2 + 1 = 141 from rfl, show 138 + 1 = 139 from rfl,
    show 138 + 2 = 140 from rfl, log2_139, log2_138]

/-- **Regime B (`w = 192, n = 2 ^ 130, ℓ = 1024, q = qInst = qep = 138, T_A = 2 ^ 140`) closed
witness**: all hypotheses of `abortQuery_fits_and_io_le` (including `RAMWidthOK` at
`16 * sessionTimeH`) plus `hPt` and both unconditional `ShortAnsNonemptyAt` witnesses. -/
theorem sessPrimCapDeadBranch_regimeB_witness :
    let w := 192
    let ℓ := 1024
    let n := 2 ^ 130
    (∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512) ∧
    ShortAnsNonemptyAt (sessPrimSpec ℓ X25519Pt) (sessPrimAllCapBudget ℓ) ∧
    ShortAnsNonemptyAt (MPrimGA ℓ X25519Pt) (mprimAllCapBudget ℓ) ∧
    RAMWordWindow w ∧
    RAMWidthOK w (16 * sessionTimeH ℓ 138 138 (2 ^ 140) n) (sessionIOBound ℓ 138 n) := by
  intro w ℓ n
  refine ⟨x25519Pt_encode_le_512', shortAnsNonemptyAt_sessPrimAllCapBudget x25519Pt_encode_le_512',
    shortAnsNonemptyAt_mprimAllCapBudget x25519Pt_encode_le_512', ⟨by decide, by decide⟩, ?_⟩
  unfold RAMWidthOK sessionTimeH CryptoVerification.E2E.Abstract.sessionStepTimeMax
    CryptoVerification.E2E.Abstract.sessionPrimCap
  rw [sessionIOBound_138_eq, sessionCostSum_138_eq]
  unfold ramTime ramTimeK ramQueryIOK ramTime0 linkOverhead
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by decide) (by decide))

end Witnesses

end Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch
