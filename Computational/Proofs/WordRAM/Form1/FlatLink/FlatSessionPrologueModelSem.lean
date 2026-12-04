/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import restrictAnsPred, eqOnAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2B -- proof-setup: allow-public-import FlatModelCtx, FlatModelMid, FlatModelSpec, flatModelStage1Raw, flatModelStage1Comp, flatModelStage2Raw, flatModelStage2Comp appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore -- proof-setup: allow-public-import HybS0, hybImpl, hybS0CapBudget, hybLiftMP_adv, hybLiftMP_coin appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim -- proof-setup: allow-public-import hybChainOfSum, hybChainOfId appear in public signatures
public import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness -- proof-setup: allow-public-import AnswersFitAt appears in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.BankedSessionSpecs
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch

/-!
# Flat Bank-`0..3` Model → Session Query-Bound & Honest-Semantics Bridges (`FlatSessionPrologueModelSem`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides the semantic & query-bound bridges connecting `flatModelPrologue_{adv,coin}` and
`flatModelAdvSub_{adv,coin}` directly to `FlatSessBaseEnv` and `R.eval1Kernel` / `R.eval2Kernel`:

1. **Generic `flatLiftStage1ToOut` & `ramRunHaltsFlat` Query-Bound Lemmas (`§1`):**
   reused by both Model (`A → R_pref`) and CLI (`A → R_adapt → R_pref`).
2. **Model Stage-1 + Stage-2 Prefix Query Bounds (`§2`):**
   `flatModelProl_noChal_adv`, `flatModelProl_noChain_{adv,coin}`, `flatModelStage1Raw_zero_inr`,
   and `flatModelProl_prefixQueries_le_{adv,coin}` (proving exact total `MPrimGA` query bound
   `Q_P_tot` directly from `FlatModelSpec`).
3. **Model Honest-Semantics Correspondence (`§3`):**
   `FlatModelNoAbortPred`, `simPrim{Adv,Coin}_hybImpl_flatLiftStage1ToOut_*`,
   `flatModel_honest_stage1_{probComp_eq_pre,support_inv_pre}`, and
   `flatModel_honest_stage2_comp_eq_pred`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem

open OracleComp OracleSpec
open CryptoVerification.E2E (stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA mprimAnsBudget simMPrimAdv)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec RAMCfg RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep RAMTransducerMid ShortAnsAt
  TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM
  evalRAMPhase packBits ramCanonQueriesWhere ramInstrPreCost ramLoad ramRunHaltsAt ramRunPhase
  ramRunWithin ramStep ramStepWithin restrictAnsAt runRAMHandleLoop runRAMStage1Loop specAnsAt
  stepFuel supportAnsAt unpackWords wordsFor writeWords)
open SessionPrim (sessPrimImpl)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (eqOnAnsPred
  restrictAnsAt_eq_restrictAnsPred restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase (oracleComp_bind_congr_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem (advContOfCfg_at_nonquery
  advContOfCfg_at_query adv_query_step_next isQueryBoundP_bind_zero_left
  isQueryBoundP_liftComp_unif_zero isQueryBoundP_ramStepWithin_nonquery pc_isSome_of_noFault
  ramKindBudgetAt_step_nonquery ramKindBudgetAt_step_query ramStepWithin_det_of_nonQueryNonRand
  ramStepWithin_query_classify ramStepWithin_rand_classify runRAMHandleLoop_rand
  runRAMStage1Loop_rand shortAnsNonemptyAt_sum simulateQ_restrictAnsAt_liftComp_unif
  simulateQ_restrictAnsPred_liftComp_unif supportAnsAt_ramStepWithin_nonquery_eq
  support_evalRAMPhase_of_haltsFlat)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (capInrChal)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere
  shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt clsPredTwoSum
  unpackWords_length)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv simPrimCoin
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (ramCanonQueriesAt_at_query)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (sessPrimImpl_shortAnsAt_allCapBudget)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybS0 hybImpl hybLiftMP_adv
  hybLiftMP_coin hybS0CapBudget liftMPrimToHybS0 shortAnsAt_hybAdv_inl_inl_iff
  shortAnsAt_hybCoin_inl_iff simPrimAdv_hybImpl_liftMPrimToHybS0)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim (hybChainOfId hybChainOfSum)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  ramRunHaltsFlat)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatModelCtx FlatModelMid
  FlatModelPausedAdvOKAt FlatModelSpec RAMKindBudgetAt advContOfCfg advQueryCont flatLiftStage1ToOut
  flatModelDfltCtx flatModelStage1Comp flatModelStage1Loop flatModelStage1Raw flatR2QBufOK)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A (
  decode_of_flatR2QBufOK_true flatModelStage2Comp flatModelStage2Loop flatModelStage2Raw)

/-! ## §1. Generic `flatLiftStage1ToOut` & `ramRunHaltsFlat` Query-Bound Bridges -/

section GenericFlatQB

/-- Decidable `MPrimGA`-only predicate on `unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)`. -/
abbrev flatMPrimPred {Pt : Type} [BitCodec Pt] {ℓ : ℕ} :
    (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain → Prop :=
  fun q => (match q with | .inr (.inl _) => true | _ => false) = true

/-- Decidable `SessGA`-only predicate on `unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)`. -/
abbrev flatSessPred {Pt : Type} [BitCodec Pt] {ℓ : ℕ} :
    (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain → Prop :=
  fun q => (match q with | .inr (.inr _) => true | _ => false) = true

/-- Prefix-only predicate on `unifSpec + (HybS0 w ℓ Pt + G)` (`MPrimGA` queries only). -/
abbrev flatPrefPredSum (w ℓ : ℕ) (Pt : Type) {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec Pt] [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] :
    (unifSpec + (HybS0 w ℓ Pt + G)).Domain → Prop :=
  fun q => liftPred (fun t => match t with | .inl (.inl _) => true | _ => false) q = true

/-- Prefix-only predicate on `unifSpec + HybS0 w ℓ Pt` (`MPrimGA` queries only). -/
abbrev flatPrefPredCoin (w ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (unifSpec + HybS0 w ℓ Pt).Domain → Prop :=
  fun q => liftPred (fun t => match t with | .inl _ => true | _ => false) q = true

private theorem isQueryBoundP_qbind_flat {ι : Type} {spec : OracleSpec.{0, 0} ι} {β : Type}
    (t : spec.Domain) (mx : spec.Range t → OracleComp spec β)
    (P : spec.Domain → Prop) [DecidablePred P] (n : ℕ) :
    IsQueryBoundP ((query (spec := spec) t : OracleComp spec (spec.Range t)) >>= mx) P n ↔
      (¬ P t ∨ 0 < n) ∧ ∀ r, IsQueryBoundP (mx r) P (if P t then n - 1 else n) :=
  isQueryBoundP_query_bind_iff P t mx n

/-- Bind-zero helper: if `X` makes `0` `pred` queries and every `K a` makes `≤ B`, then `X >>= K`
makes `≤ B`. -/
theorem isQueryBoundP_bind_zero_left_flat {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {X : OracleComp spec α} {K : α → OracleComp spec β} {pred : spec.Domain → Prop}
    [DecidablePred pred] {B : ℕ}
    (hX : IsQueryBoundP X pred 0)
    (hK : ∀ a ∈ support X, IsQueryBoundP (K a) pred B) :
    IsQueryBoundP (X >>= K) pred B :=
  isQueryBoundP_bind_zero_left hX hK

/-- Any predicate that is false on `unifSpec` and on `liftMP` has `0` queries in
`flatLiftStage1ToOut liftMP dflt X`. -/
theorem isQueryBoundP_flatLiftStage1ToOut_zero {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ}
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    {α : Type} (dflt : α)
    (pred : (unifSpec + specAnsAt spec_out ansOut).Domain → Prop)
    [DecidablePred pred]
    (hUnif : ∀ u, ¬ pred (.inl u))
    (hLift : ∀ pq, IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq)) pred 0)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (flatLiftStage1ToOut liftMP dflt X))
      pred 0 := by
  induction X using OracleComp.inductionOn with
  | pure a => simp only [flatLiftStage1ToOut, OracleComp.construct_pure, simulateQ_pure, isQueryBoundP_pure]
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (liftM (OracleSpec.query (spec := unifSpec + spec_out) (.inl u)) >>=
            fun v => flatLiftStage1ToOut liftMP dflt (mx v))) pred 0
        rw [simulateQ_bind, simulateQ_spec_query]
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) >>= _) pred 0
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inl (hUnif u), fun v => ?_⟩
        simp only [hUnif u, ↓reduceIte]; exact ih v
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (liftMP pq >>= fun a => flatLiftStage1ToOut liftMP dflt (mx a))) pred 0
        rw [simulateQ_bind]
        exact isQueryBoundP_bind_zero_left (hLift pq) (fun a _ => ih a)
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (pure dflt)) pred 0
        simp [simulateQ_pure]

/-- Shared Stage-1+2 `MPrimGA` query-bound transfer across any `liftMP` preserving `mprimAnsBudget`. -/
private theorem isQueryBoundP_flatLiftStage1ToOut_bind_gen {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansSess : (SessGA ℓ).Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (pred : (unifSpec + specAnsAt spec_out ansOut).Domain → Prop) [DecidablePred pred]
    (hUnif : ∀ u, ¬ pred (.inl u))
    {α β γ : Type} (dflt : α)
    (hLiftStep : ∀ pq (k : (MPrimGA ℓ Pt).Range pq → OracleComp (unifSpec + spec_out) γ) (n : ℕ),
      0 < n →
      (∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (k a)) pred (n - 1)) →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq >>= k)) pred n)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (K₀ : α → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (K₁ : α → OracleComp (unifSpec + spec_out) γ) {B : ℕ}
    (hX0 : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) flatSessPred 0)
    (hBind : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (X >>= K₀)) flatMPrimPred B)
    (hK : ∀ a q_sub,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (K₀ a)) flatMPrimPred q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (K₁ a)) pred q_sub) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (flatLiftStage1ToOut liftMP dflt X >>= K₁))
      pred B := by
  induction X using OracleComp.inductionOn generalizing B with
  | pure a =>
      simp only [flatLiftStage1ToOut, OracleComp.construct_pure, pure_bind] at hBind ⊢
      exact hK a B hBind
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          ((liftM (OracleSpec.query (spec := unifSpec + spec_out) (.inl u)) >>=
            fun v => flatLiftStage1ToOut liftMP dflt (mx v)) >>= K₁)) pred B
        rw [bind_assoc, simulateQ_bind, simulateQ_spec_query]
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) >>= _) pred B
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inl (hUnif u), fun v => ?_⟩
        simp only [hUnif u, ↓reduceIte]
        rw [simulateQ_bind, simulateQ_spec_query] at hX0
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (.inl u)) >>= _) flatSessPred 0 at hX0
        rw [isQueryBoundP_query_bind_iff] at hX0
        rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at hBind
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (.inl u)) >>= _) flatMPrimPred B at hBind
        rw [isQueryBoundP_query_bind_iff] at hBind
        exact ih v (by simpa using hX0.2 v) (by simpa using hBind.2 v)
      · rw [simulateQ_bind, simulateQ_spec_query] at hX0
        rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at hBind
        simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hX0 hBind
        rw [isQueryBoundP_qbind_flat] at hX0 hBind
        have hPos : 0 < B := hBind.1.resolve_left (by simp)
        change IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          ((liftMP pq >>= fun a => flatLiftStage1ToOut liftMP dflt (mx a)) >>= K₁)) pred B
        rw [bind_assoc]
        refine hLiftStep pq _ B hPos fun a ha => ?_
        have hIn := (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) ansSess pq a).2 ha
        exact ih a (by simpa using hX0.2 ⟨a, hIn⟩) (by simpa using hBind.2 ⟨a, hIn⟩)
      · rw [simulateQ_bind, simulateQ_spec_query] at hX0
        simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hX0
        rw [isQueryBoundP_qbind_flat] at hX0
        rcases hX0.1 with hF | hLt
        · simp at hF
        · omega

/-- Transfers a combined Stage-1 + Stage-2 `MPrimGA` query bound `B` through
`flatLiftStage1ToOut (hybLiftMP_adv w ℓ W_leaf)` to any Stage-2 continuation `K₁`. -/
theorem isQueryBoundP_flatLiftStage1ToOut_bind_adv {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansSess : (SessGA ℓ).Domain → ℕ} {bChal : W_leaf.Domain → ℕ}
    {α β γ : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (K₀ : α → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (K₁ : α → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) γ) {B : ℕ}
    (hX0 : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) flatSessPred 0)
    (hBind : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (X >>= K₀)) flatMPrimPred B)
    (hK : ∀ a q_sub,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (K₀ a)) flatMPrimPred q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) bChal)) (K₁ a))
        (flatPrefPredSum w ℓ Pt W_leaf) q_sub) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) bChal))
        (flatLiftStage1ToOut (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) dflt X >>= K₁))
      (flatPrefPredSum w ℓ Pt W_leaf) B :=
  isQueryBoundP_flatLiftStage1ToOut_bind_gen (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf)
    (flatPrefPredSum w ℓ Pt W_leaf) (fun _ => by simp [liftPred]) dflt
    (fun pq k n hPos hk => by
      let k' : (unifSpec + (HybS0 w ℓ Pt + W_leaf)).Range (.inr (.inl (.inl ⟨pq⟩))) →
          OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) γ := k
      change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) bChal))
        (liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl (.inl ⟨pq⟩)))) >>= k')) _ n
      rw [simulateQ_bind, simulateQ_spec_query]
      simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      rw [isQueryBoundP_qbind_flat]
      refine ⟨Or.inr hPos, fun a => ?_⟩
      change IsQueryBoundP _ (flatPrefPredSum w ℓ Pt W_leaf) (if true = true then n - 1 else n)
      simp only [↓reduceIte]
      exact hk a.1 ((shortAnsAt_hybAdv_inl_inl_iff (Pt := Pt) (w := w) pq a.1).1 a.2))
    X K₀ K₁ hX0 hBind hK

/-- Coin-mode twin of `isQueryBoundP_flatLiftStage1ToOut_bind_adv`. -/
theorem isQueryBoundP_flatLiftStage1ToOut_bind_coin {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {ansSess : (SessGA ℓ).Domain → ℕ}
    {α β γ : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (K₀ : α → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (K₁ : α → OracleComp (unifSpec + HybS0 w ℓ Pt) γ) {B : ℕ}
    (hX0 : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) flatSessPred 0)
    (hBind : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (X >>= K₀)) flatMPrimPred B)
    (hK : ∀ a q_sub,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (K₀ a)) flatMPrimPred q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt)
        (hybS0CapBudget (Pt := Pt) w ℓ)) (K₁ a)) (flatPrefPredCoin w ℓ Pt) q_sub) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ))
        (flatLiftStage1ToOut (hybLiftMP_coin (Pt := Pt) w ℓ) dflt X >>= K₁))
      (flatPrefPredCoin w ℓ Pt) B :=
  isQueryBoundP_flatLiftStage1ToOut_bind_gen (hybLiftMP_coin (Pt := Pt) w ℓ)
    (flatPrefPredCoin w ℓ Pt) (fun _ => by simp [liftPred]) dflt
    (fun pq k n hPos hk => by
      let k' : (unifSpec + HybS0 w ℓ Pt).Range (.inr (.inl ⟨pq⟩)) →
          OracleComp (unifSpec + HybS0 w ℓ Pt) γ := k
      change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt)
        (hybS0CapBudget (Pt := Pt) w ℓ))
        (liftM (OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inr (.inl ⟨pq⟩))) >>= k')) _ n
      rw [simulateQ_bind, simulateQ_spec_query]
      simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      rw [isQueryBoundP_qbind_flat]
      refine ⟨Or.inr hPos, fun a => ?_⟩
      change IsQueryBoundP _ (flatPrefPredCoin w ℓ Pt) (if true = true then n - 1 else n)
      simp only [↓reduceIte]
      exact hk a.1 ((shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) pq a.1).1 a.2))
    X K₀ K₁ hX0 hBind hK

private theorem support_restrictAnsAt_nonempty {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansB : spec.Domain → ℕ} (hNE : ShortAnsNonemptyAt spec ansB)
    {α : Type} (mx : OracleComp (unifSpec + spec) α) :
    (supportAnsAt (spec := spec) ansB mx).Nonempty := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp [supportAnsAt]⟩
  | query_bind q cont ih =>
      rcases q with u | sq
      · obtain ⟨a, ha⟩ := ih ⟨0, Nat.zero_lt_succ u⟩
        unfold supportAnsAt at ha ⊢; rw [simulateQ_bind, simulateQ_spec_query]
        exact ⟨a, (mem_support_bind_iff _ _ _).2 ⟨⟨0, Nat.zero_lt_succ u⟩, by simp [restrictAnsAt], ha⟩⟩
      · obtain ⟨ans, hShort⟩ := hNE sq
        obtain ⟨a, ha⟩ := ih ans
        unfold supportAnsAt at ha ⊢; rw [simulateQ_bind, simulateQ_spec_query]
        refine ⟨a, (mem_support_bind_iff _ _ _).2 ⟨ans, ?_, ha⟩⟩
        simp only [restrictAnsAt, map_eq_bind_pure_comp]
        exact (mem_support_bind_iff _ _ _).2 ⟨⟨ans, hShort⟩, by simp, by simp⟩

/-- From `ramRunHaltsFlat` and `ShortAnsNonemptyAt`, there is at least one reachable halting branch
satisfying `post` with `qP₀ ≤ qP` and `qG₀ ≤ qG`. -/
theorem ramRunHaltsFlat_exists_halt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hNE : ShortAnsNonemptyAt spec ansB) :
    ∀ {fuel qP₀ qG₀ wP₀ : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q S ansB memOK post fuel qP₀ qG₀ wP₀ c →
      ∃ out snap tU qP qG wP, qP₀ ≤ qP ∧ qG₀ ≤ qG ∧ post out snap tU qP qG wP
  | 0, _, _, _, _, h => False.elim h
  | fuel + 1, qP₀, qG₀, wP₀, c, ⟨_, _, _, _, _, hStep⟩ => by
      obtain ⟨st, hst⟩ := support_restrictAnsAt_nonempty hNE
        (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)
      have hNext := hStep st hst
      cases st with
      | fault => exact False.elim hNext
      | halt out c' => exact ⟨out, ⟨c'.data, c'.touched⟩, c'.time, qP₀, qG₀, wP₀, le_rfl, le_rfl, hNext.2.2.2.2⟩
      | next c' =>
          obtain ⟨out, snap, tU, qP, qG, wP, hqP, hqG, hPost⟩ := ramRunHaltsFlat_exists_halt hNE hNext
          exact ⟨out, snap, tU, qP, qG, wP, by split_ifs at hqP <;> omega, by split_ifs at hqG <;> omega, hPost⟩

private theorem ramStepWithin_query_eq {ιS : Type} (sp : OracleSpec ιS)
    [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {ptr len outR outLen : Fin r}
    {q : sp.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T)
    (hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := sp.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem)) :
    ramStepWithin (spec := sp) w RAMMacros.none T p c =
      (liftM (OracleSpec.query (spec := unifSpec + sp) (.inr q)) >>= fun ans =>
        let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', sp.Range q')
        let ws := packBits w bits
        let c' : RAMCfg r :=
          { pc := c.pc + 1
            data := ⟨Function.update c.data.regs outLen bits.length,
                     writeWords c.data.mem (c.data.regs outR) ws⟩
            time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
            queries := c.queries + 1
            touched := c.touched ∪
              Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
              Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
        if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) then
          if c'.time ≤ T then pure (RAMStep.next c') else pure RAMStep.fault
        else pure RAMStep.fault) := by
  unfold ramStepWithin ramStep; rw [hp]; dsimp only [ramInstrPreCost]
  simp only [show c.time + (1 + wordsFor w (c.data.regs len)) ≤ T by omega,
    ↓reduceIte, hFit, hDec, bind_assoc]
  refine bind_congr fun ans => ?_; split_ifs <;> simp_all [pure_bind, Finset.union_assoc]

private theorem isQueryBoundP_sess_zero_of_ramRunHaltsFlat {Pt : Type} [BitCodec Pt]
    {ℓ r w maxTime Q S n_sess : ℕ} {p : RAMProgram r}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hLawS : LawfulBitCodec (SessGA ℓ).Domain) :
    ∀ {fuel qP₀ qG₀ wP₀ : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p maxTime Q S
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess) memOK post fuel qP₀ qG₀ wP₀ c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ n_sess qPredSess false) p maxTime
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess) fuel c →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p maxTime fuel c))
        flatSessPred 0
  | 0, _, _, _, _, hH, _ => False.elim hH
  | fuel + 1, qP₀, qG₀, wP₀, c, hH, hC => by
      obtain ⟨_, _, _, _, _, hStep⟩ := hH
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault (MPrimGA ℓ Pt + SessGA ℓ) (hStep .fault)
      unfold ramRunWithin; rw [simulateQ_bind]
      cases instr with
      | query ptr len outR outLen =>
          obtain ⟨hPre, hFit, q, rem, hDec, hNext⟩ :=
            ramStepWithin_query_classify (MPrimGA ℓ Pt + SessGA ℓ) hp (hStep .fault)
          have hC1 := hC.1; rw [hp] at hC1
          have hQBufT : flatR2QBufOK Pt ℓ n_sess qPredSess true (c.data.regs len)
              (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) := by
            rcases hC1 hPre with h1 | ⟨hF, _⟩
            · exact Or.inl h1
            · cases hF
          rcases decode_of_flatR2QBufOK_true hLawMP hLawS hQBufT hDec with
            ⟨pq, rfl, _, _⟩ | ⟨_, _, _, _, _, hBs, _⟩
          · rw [ramStepWithin_query_eq (MPrimGA ℓ Pt + SessGA ℓ) hp hPre hFit hDec,
              simulateQ_bind, simulateQ_spec_query]
            simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
            rw [isQueryBoundP_qbind_flat]
            refine ⟨Or.inl (by simp), fun a => ?_⟩
            obtain ⟨hF1, hF2, hT1, hIn⟩ := hNext a.1 a.2
            simp only [Bool.false_eq_true, ↓reduceIte, hF1, hF2, and_self, hT1, simulateQ_pure, pure_bind]
            exact isQueryBoundP_sess_zero_of_ramRunHaltsFlat hLawMP hLawS
              (hStep (.next _) hIn) (hC.2 (.next _) hIn)
          · rcases hC1 hPre with ⟨pq, hBs'⟩ | ⟨hF, _⟩
            · rw [hBs'] at hBs; exact absurd (List.cons.inj hBs).1 (by decide)
            · cases hF
      | _ =>
          refine isQueryBoundP_bind_zero_left
            (isQueryBoundP_ramStepWithin_nonquery _ (by intro u h; simp at h)
              (by intro _ _ _ _; rw [hp]; simp))
            fun st hst => ?_
          have hNext := hStep st hst
          cases st with
          | fault => exact False.elim hNext
          | halt _ _ => simp [simulateQ_pure]
          | next c' => exact isQueryBoundP_sess_zero_of_ramRunHaltsFlat hLawMP hLawS hNext (hC.2 (.next c') hst)

private theorem isQueryBoundP_mprim_bind_of_ramRunHaltsFlat {Pt : Type} [BitCodec Pt]
    {ℓ r w maxTime Q S n_sess : ℕ} {p : RAMProgram r}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {allowSess : Bool} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} {β : Type}
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNEM : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (hNES : ShortAnsNonemptyAt (SessGA ℓ) ansSess)
    (K : Option (List Bool × RAMCfg r) →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) β) :
    ∀ {fuel qP₀ qG₀ wP₀ qRem : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p maxTime Q S
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess) memOK post fuel qP₀ qG₀ wP₀ c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ n_sess qPredSess allowSess) p maxTime
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess) fuel c →
      (∀ out c' tU qP qG wP, post out ⟨c'.data, c'.touched⟩ tU qP qG wP →
        qP₀ ≤ qP → qP - qP₀ ≤ qRem ∧
        IsQueryBoundP (K (some (out, c'))) flatMPrimPred (qRem - (qP - qP₀))) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p maxTime fuel c) >>= K)
        flatMPrimPred qRem
  | 0, _, _, _, _, _, hH, _, _ => False.elim hH
  | fuel + 1, qP₀, qG₀, wP₀, qRem, c, hH, hC, hK => by
      obtain ⟨_, _, _, _, _, hStep⟩ := hH
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault (MPrimGA ℓ Pt + SessGA ℓ) (hStep .fault)
      unfold ramRunWithin; rw [simulateQ_bind, bind_assoc]
      cases instr with
      | query ptr len outR outLen =>
          obtain ⟨hPre, hFit, q, rem, hDec, hNext⟩ :=
            ramStepWithin_query_classify (MPrimGA ℓ Pt + SessGA ℓ) hp (hStep .fault)
          have hC1 := hC.1; rw [hp] at hC1
          have hQBufT : flatR2QBufOK Pt ℓ n_sess qPredSess true (c.data.regs len)
              (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) := by
            rcases hC1 hPre with h1 | ⟨_, h2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨rfl, h2⟩
          rw [ramStepWithin_query_eq (MPrimGA ℓ Pt + SessGA ℓ) hp hPre hFit hDec,
            simulateQ_bind, simulateQ_spec_query]
          simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
          rw [isQueryBoundP_qbind_flat]
          rcases decode_of_flatR2QBufOK_true hLawMP hLawS hQBufT hDec with
            ⟨pq, rfl, hBs, _⟩ | ⟨sq, rfl, _, _, _, hBs, _⟩
          · have hHeadF : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false := by
              rw [hBs]; rfl
            have hPos : 0 < qRem := by
              obtain ⟨a0, ha0⟩ := hNEM pq
              obtain ⟨_, _, _, hIn0⟩ := hNext a0 ((shortAnsAt_sum_inl_iff _ _ pq a0).2 ha0)
              have hN0 := hStep (.next _) hIn0
              simp only [hp, hHeadF, beq_self_eq_true, ↓reduceIte, Bool.not_true,
                Bool.and_false, Bool.false_eq_true] at hN0
              obtain ⟨outH, snapH, tUH, qPH, qGH, wPH, hqPH, _, hPostH⟩ :=
                ramRunHaltsFlat_exists_halt (shortAnsNonemptyAt_sum hNEM hNES) hN0
              have := (hK outH ⟨0, snapH.data, 0, 0, snapH.touched⟩ tUH qPH qGH wPH hPostH (by omega)).1
              omega
            refine ⟨Or.inr hPos, fun a => ?_⟩
            obtain ⟨hF1, hF2, hT1, hIn⟩ := hNext a.1 a.2
            simp only [↓reduceIte, hF1, hF2, and_self, hT1, simulateQ_pure, pure_bind]
            have hN := hStep (.next _) hIn
            simp only [hp, hHeadF, beq_self_eq_true, ↓reduceIte, Bool.not_true,
              Bool.and_false, Bool.false_eq_true] at hN
            exact isQueryBoundP_mprim_bind_of_ramRunHaltsFlat hLawMP hLawS hNEM hNES K
              (qP₀ := qP₀ + 1) (qRem := qRem - 1) hN (hC.2 (.next _) hIn)
              fun out c'' tU qP qG wP hP hqPGe =>
                have hKP := hK out c'' tU qP qG wP hP (by omega)
                ⟨by omega, isQueryBoundP_mono_nat hKP.2 (by omega)⟩
          · have hHeadT : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some true := by
              rw [hBs]; rfl
            refine ⟨Or.inl (by simp), fun a => ?_⟩
            obtain ⟨hF1, hF2, hT1, hIn⟩ := hNext a.1 a.2
            simp only [Bool.false_eq_true, ↓reduceIte, hF1, hF2, and_self, hT1, simulateQ_pure, pure_bind]
            have hN := hStep (.next _) hIn
            simp only [hp, hHeadT] at hN
            exact isQueryBoundP_mprim_bind_of_ramRunHaltsFlat hLawMP hLawS hNEM hNES K
              hN (hC.2 (.next _) hIn) hK
      | _ =>
          refine isQueryBoundP_bind_zero_left
            (isQueryBoundP_ramStepWithin_nonquery _ (by intro u h; simp at h)
              (by intro _ _ _ _; rw [hp]; simp))
            fun st hst => ?_
          have hNext := hStep st hst
          cases st with
          | fault => exact False.elim hNext
          | halt out c' =>
              simp only [simulateQ_pure, pure_bind]
              simpa using (hK out c' c'.time qP₀ qG₀ wP₀ hNext.2.2.2.2 le_rfl).2
          | next c' =>
              have hNext' : ramRunHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p maxTime Q S
                  (ansBudgetSum (mprimAnsBudget ℓ) ansSess) memOK post fuel qP₀ qG₀ wP₀ c' := by
                simpa [hp] using hNext
              exact isQueryBoundP_mprim_bind_of_ramRunHaltsFlat hLawMP hLawS hNEM hNES K
                hNext' (hC.2 (.next c') hst) hK

/-- Phase-level wrapper for `isQueryBoundP_sess_zero_of_ramRunHaltsFlat`. -/
theorem isQueryBoundP_sess_zero_evalRAMPhase_of_flat {Pt : Type} [BitCodec Pt]
    {ℓ r w T Q S n_sess : ℕ} {p : RAMProgram r}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hH : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p T Q S
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) memOK post snap bs)
    (hC : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false) p T
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap bs) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T snap bs))
      flatSessPred 0 := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH
  unfold evalRAMPhase ramRunPhase; simp only [hLoad, simulateQ_bind]
  exact isQueryBoundP_bind_zero_left
    (isQueryBoundP_sess_zero_of_ramRunHaltsFlat hLawMP hLawS hRun (hC c₀ hLoad))
    fun res _ => by cases res <;> simp [simulateQ_pure]

/-- Phase-level wrapper for `isQueryBoundP_mprim_bind_of_ramRunHaltsFlat`. -/
theorem isQueryBoundP_mprim_bind_evalRAMPhase_of_flat {Pt : Type} [BitCodec Pt]
    {ℓ r w T Q S n_sess qRem : ℕ} {p : RAMProgram r}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {allowSess : Bool} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {β : Type}
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNEM : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (hNES : ShortAnsNonemptyAt (SessGA ℓ) ansSess)
    (hH : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p T Q S
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) memOK post snap bs)
    (hC : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess allowSess) p T
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap bs)
    (K : List Bool × RAMSnapshot r →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) β)
    (hK : ∀ out snap' tU qP qG wP, post out snap' tU qP qG wP →
      qP ≤ qRem ∧ IsQueryBoundP (K (out, snap')) flatMPrimPred (qRem - qP)) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T snap bs) >>= K)
      flatMPrimPred qRem := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH
  unfold evalRAMPhase ramRunPhase; simp only [hLoad, simulateQ_bind, bind_assoc]
  refine isQueryBoundP_mprim_bind_of_ramRunHaltsFlat hLawMP hLawS hNEM hNES
    (fun res => simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (match res with
        | some (out, c') => pure (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot r))
        | none => pure ([], RAMSnapshot.empty r)) >>= K)
    hRun (hC c₀ hLoad) fun out c' tU qP qG wP hP _ => ?_
  simpa only [Nat.sub_zero, simulateQ_pure, pure_bind] using hK out ⟨c'.data, c'.touched⟩ tU qP qG wP hP

/-- Generic `flatLiftStage1ToOut (hybLiftMP_adv ...)` makes `0` challenge (`W_leaf`) queries. -/
theorem flatLiftStage1_noChal_adv {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιL : Type} {W_leaf : OracleSpec.{0, 0} ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ} {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (flatLiftStage1ToOut (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) dflt X))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0 :=
  isQueryBoundP_flatLiftStage1ToOut_zero _ _ _ (by intro u; simp [liftPred])
    (fun pq => by
      change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl (.inl ⟨pq⟩))) :
          OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) _)) _ 0
      simp only [simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp]
      exact (isQueryBoundP_qbind_flat _ _ _ _).2
        ⟨Or.inl (by simp [liftPred, clsPredTwoSum]), fun _ => by simp [liftPred, clsPredTwoSum]⟩)
    X

/-- Generic `flatLiftStage1ToOut (hybLiftMP_adv ...)` makes `0` chain (`SessPrim`) queries. -/
theorem flatLiftStage1_noChain_adv {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιL : Type} {W_leaf : OracleSpec.{0, 0} ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ} {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (flatLiftStage1ToOut (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) dflt X))
      (fun q => liftPred (fun t => (hybChainOfSum w ℓ Pt W_leaf t).isSome) q = true) 0 :=
  isQueryBoundP_flatLiftStage1ToOut_zero _ _ _ (by intro u; simp [liftPred])
    (fun pq => by
      change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl (.inl ⟨pq⟩))) :
          OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) _)) _ 0
      simp only [simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp]
      exact (isQueryBoundP_qbind_flat _ _ _ _).2
        ⟨Or.inl (by simp [liftPred, hybChainOfSum]), fun _ => by simp [liftPred, hybChainOfSum]⟩)
    X

/-- Generic `flatLiftStage1ToOut (hybLiftMP_coin ...)` makes `0` chain (`SessPrim`) queries. -/
theorem flatLiftStage1_noChain_coin {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ))
        (flatLiftStage1ToOut (hybLiftMP_coin (Pt := Pt) w ℓ) dflt X))
      (fun q => liftPred (fun t => (hybChainOfId w ℓ Pt t).isSome) q = true) 0 :=
  isQueryBoundP_flatLiftStage1ToOut_zero _ _ _ (by intro u; simp [liftPred])
    (fun pq => by
      change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt)
        (hybS0CapBudget (Pt := Pt) w ℓ))
        (OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inr (.inl ⟨pq⟩)) :
          OracleComp (unifSpec + HybS0 w ℓ Pt) _)) _ 0
      simp only [simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp]
      exact (isQueryBoundP_qbind_flat _ _ _ _).2
        ⟨Or.inl (by simp [liftPred, hybChainOfId]), fun _ => by simp [liftPred, hybChainOfId]⟩)
    X

/-- Transfers a `ramStepWithin` non-query step across specs (`S₁ → MPrimGA ℓ Pt + SessGA ℓ`) inside
`IsQueryBoundP`. -/
theorem isQueryBoundP_ramStepWithin_nonquery_transfer {ι1 : Type}
    (S₁ : OracleSpec.{0, 0} ι1) [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r w T B : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ans₁ : S₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ}
    {β : Type} {K : RAMStep r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β}
    {P : (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess)).Domain → Prop}
    [DecidablePred P]
    (hPUnif : ∀ u, ¬ P (.inl u))
    (hNoQ : ∀ ptr len outR outLen, p[c.pc]? ≠ some (.query ptr len outR outLen))
    (hK : ∀ st, st ∈ supportAnsAt (spec := S₁) ans₁ (ramStepWithin (spec := S₁) w RAMMacros.none T p c) →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (K st)) P B) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T p c >>= K)) P B := by
  rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left
    (isQueryBoundP_ramStepWithin_nonquery _ hPUnif hNoQ) fun st hst => hK st ?_
  rwa [supportAnsAt_ramStepWithin_nonquery_eq S₁ (MPrimGA ℓ Pt + SessGA ℓ) _ _ hNoQ]

/-- Unified non-query (`rand` + deterministic) congruence step for `ramStepWithin` across specs `S₁`
and `S₂` under any two maps `F`, `G` that commute with uniform `.inl` queries. -/
theorem ramStepWithin_nonquery_bind_congr {ι1 ι2 ιOut : Type}
    (S₁ : OracleSpec ι1) (S₂ : OracleSpec ι2) {Out : OracleSpec ιOut}
    [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {instr : RAMInstr r}
    {ans₁ : S₁.Domain → ℕ} {α β γ : Type}
    (F : OracleComp (unifSpec + S₂) α → OracleComp (unifSpec + Out) γ)
    (G : OracleComp (unifSpec + S₁) β → OracleComp (unifSpec + Out) γ)
    (K₂ : RAMStep r → OracleComp (unifSpec + S₂) α)
    (K₁ : RAMStep r → OracleComp (unifSpec + S₁) β)
    (hp : p[c.pc]? = some instr)
    (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen)
    (hNoFault : .fault ∉ supportAnsAt (spec := S₁) ans₁ (ramStepWithin (spec := S₁) w RAMMacros.none T p c))
    (hRand : ∀ (n : ℕ) (k₂ : Fin (n + 1) → OracleComp (unifSpec + S₂) α)
        (k₁ : Fin (n + 1) → OracleComp (unifSpec + S₁) β),
      (∀ v, F (k₂ v) = G (k₁ v)) →
      F (liftM (OracleSpec.query (spec := unifSpec + S₂) (.inl n)) >>= k₂) =
      G (liftM (OracleSpec.query (spec := unifSpec + S₁) (.inl n)) >>= k₁))
    (hNext : ∀ c', .next c' ∈ supportAnsAt (spec := S₁) ans₁ (ramStepWithin (spec := S₁) w RAMMacros.none T p c) →
      F (K₂ (.next c')) = G (K₁ (.next c')))
    (hHalt : ∀ out c', .halt out c' ∈ supportAnsAt (spec := S₁) ans₁ (ramStepWithin (spec := S₁) w RAMMacros.none T p c) →
      F (K₂ (.halt out c')) = G (K₁ (.halt out c'))) :
    F (ramStepWithin (spec := S₂) w RAMMacros.none T p c >>= K₂) =
    G (ramStepWithin (spec := S₁) w RAMMacros.none T p c >>= K₁) := by
  by_cases hR : ∃ dst lim, instr = .rand dst lim
  · rcases hR with ⟨dst, lim, rfl⟩
    obtain ⟨_, hAll, hStepR⟩ := ramStepWithin_rand_classify S₁ hp hNoFault
    rw [hStepR S₂, hStepR S₁, bind_assoc, bind_assoc]
    exact hRand _ _ _ fun v => by simp only [pure_bind]; exact hNext _ (hAll v).2
  · have hNR : ∀ dst lim, instr ≠ .rand dst lim := fun dst lim h => hR ⟨dst, lim, h⟩
    obtain ⟨st, hSt₁, hSt₂⟩ := ramStepWithin_det_of_nonQueryNonRand S₁ S₂ hp hNQ hNR
    rw [hSt₁, hSt₂, pure_bind, pure_bind]
    have hIn : st ∈ supportAnsAt (spec := S₁) ans₁ (ramStepWithin (spec := S₁) w RAMMacros.none T p c) := by
      rw [hSt₁]; simp [supportAnsAt]
    cases st with
    | fault => exact False.elim (hNoFault hIn)
    | next c' => exact hNext c' hIn
    | halt out c' => exact hHalt out c' hIn

/-- Transfers `eqOnAnsAt ansSess (f <$> simulateQ (simMPrimAdv MP (SessGA ℓ)) X) Y` to equality of
`stageOneAsProbComp` whenever `X` emits `0` `SessGA` queries under `restrictAnsAt`. -/
theorem stageOneAsProbComp_map_eq_of_eqOnAnsAt
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ansSess : (SessGA ℓ).Domain → ℕ} {α β : Type} (dβ : β)
    (f : α → β) (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (Y : OracleComp (unifSpec + SessGA ℓ) β)
    (hX0 : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) flatSessPred 0)
    (hEq : eqOnAnsAt (spec := SessGA ℓ) ansSess
      (f <$> simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X) Y) :
    f <$> stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X) =
      stageOneAsProbComp Y := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  have hZero : IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) (fun q => q.isRight = true) 0 := by
    clear hEq
    induction X using OracleComp.inductionOn with
    | pure _ => simp [simulateQ_pure]
    | query_bind q mx ih =>
        rcases q with u | (pq | sq)
        · rw [simulateQ_bind, simulateQ_spec_query] at hX0
          change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (.inl u)) >>= _) flatSessPred 0 at hX0
          rw [isQueryBoundP_query_bind_iff] at hX0
          simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv]
          change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (SessGA ℓ) ansSess)
            (.inl u)) >>= _) (fun q => Sum.isRight q = true) 0
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by simp), fun v => by simpa using ih v (by simpa using hX0.2 v)⟩
        · rw [simulateQ_bind, simulateQ_spec_query] at hX0
          simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hX0
          rw [isQueryBoundP_qbind_flat] at hX0
          rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
          refine isQueryBoundP_bind_zero_left ?_ fun a ha => ?_
          · rcases pq with p | p <;>
              (simp only [simMPrimAdv, ← liftComp_eq_liftM, simulateQ_restrictAnsAt_liftComp_unif]
               exact isQueryBoundP_liftComp_unif_zero _)
          · have hS : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a := by
              rcases pq with p | p
              · simp only [simMPrimAdv, ← liftComp_eq_liftM,
                   simulateQ_restrictAnsAt_liftComp_unif, support_liftComp] at ha
                exact hMp (.inl p) a ha
              · simp only [simMPrimAdv, ← liftComp_eq_liftM,
                   simulateQ_restrictAnsAt_liftComp_unif, support_liftComp] at ha
                exact hMp (.inr p) a ha
            exact ih a (by simpa using hX0.2 ⟨a, (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) _ _ pq a).2 hS⟩)
        · rw [simulateQ_bind, simulateQ_spec_query] at hX0
          simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hX0
          rw [isQueryBoundP_qbind_flat] at hX0
          rcases hX0.1 with hF | hLt
          · simp at hF
          · omega
  have hProj : ∀ (Z : OracleComp (unifSpec + SessGA ℓ) β),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess) Z) (fun q => q.isRight = true) 0 →
      stageOneAsProbComp Z =
        OracleComp.construct (C := fun _ => ProbComp β) (fun a => pure a)
          (fun q _ rec => match q with
            | .inl u => (OracleSpec.query (spec := unifSpec) u : ProbComp (Fin (u + 1))) >>= rec
            | .inr _ => pure dβ)
          (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess) Z) := by
    intro Z hZ; induction Z using OracleComp.inductionOn with
    | pure _ => rfl
    | query_bind q mx ih =>
        rcases q with u | sq
        · rw [simulateQ_bind, simulateQ_spec_query] at hZ
          change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (SessGA ℓ) ansSess)
            (.inl u)) >>= _) (fun q => Sum.isRight q = true) 0 at hZ
          rw [isQueryBoundP_query_bind_iff] at hZ
          unfold stageOneAsProbComp at ih ⊢
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          change ((OracleSpec.query (spec := unifSpec) u : ProbComp _) >>= _) =
            ((OracleSpec.query (spec := unifSpec) u : ProbComp _) >>= _)
          exact bind_congr fun v => ih v (by simpa using hZ.2 v)
        · rw [simulateQ_bind, simulateQ_spec_query] at hZ
          simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hZ
          rw [isQueryBoundP_qbind_flat] at hZ
          rcases hZ.1 with hF | hLt
          · simp at hF
          · omega
  have hMapStage1 : ∀ (Z : OracleComp (unifSpec + SessGA ℓ) α),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess) Z) (fun q => q.isRight = true) 0 →
      f <$> stageOneAsProbComp Z = stageOneAsProbComp (f <$> Z) := by
    intro Z hZ; induction Z using OracleComp.inductionOn with
    | pure _ => simp [stageOneAsProbComp]
    | query_bind q mx ih =>
        rcases q with u | sq
        · rw [simulateQ_bind, simulateQ_spec_query] at hZ
          change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (SessGA ℓ) ansSess)
            (.inl u)) >>= _) (fun q => Sum.isRight q = true) 0 at hZ
          rw [isQueryBoundP_query_bind_iff] at hZ
          unfold stageOneAsProbComp at ih ⊢
          simp only [map_eq_bind_pure_comp, bind_assoc, simulateQ_bind, simulateQ_spec_query]
          exact bind_congr fun v => by
            simpa only [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure] using ih v (by simpa using hZ.2 v)
        · rw [simulateQ_bind, simulateQ_spec_query] at hZ
          simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hZ
          rw [isQueryBoundP_qbind_flat] at hZ
          rcases hZ.1 with hF | hLt
          · simp at hF
          · omega
  have hZeroL : IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (f <$> simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) (fun q => q.isRight = true) 0 := by
    rw [map_eq_bind_pure_comp, simulateQ_bind]
    exact isQueryBoundP_bind_zero_left hZero fun _ _ => by simp [simulateQ_pure]
  rw [hMapStage1 _ hZero, hProj _ hZeroL, hProj _ (by unfold eqOnAnsAt at hEq; rw [← hEq]; exact hZeroL)]
  unfold eqOnAnsAt at hEq; rw [hEq]

end GenericFlatQB

/-! ## §2. Model Stage-1 & Stage-2 Query Bounds -/

section ModelQueryBounds

/-- Stage-1 `flatModelPrologue_adv` makes `0` challenge (`W_leaf`) queries. -/
theorem flatModelProl_noChal_adv {ιG ιT ιL : Type}
    {G : OracleSpec ιG} {T : OracleSpec ιT} {W_leaf : OracleSpec.{0, 0} ιL}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A w T_A qFuel₁ : ℕ}
    {ansLeaf : W_leaf.Domain → ℕ}
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (flatModelStage1Comp (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) w T_A qFuel₁ p_A R ws dfltCtx))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0 :=
  flatLiftStage1_noChal_adv _ _

/-- Stage-1 `flatModelPrologue_adv` makes `0` chain (`SessPrim`) queries. -/
theorem flatModelProl_noChain_adv {ιG ιT ιL : Type}
    {G : OracleSpec ιG} {T : OracleSpec ιT} {W_leaf : OracleSpec.{0, 0} ιL}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A w T_A qFuel₁ : ℕ}
    {ansLeaf : W_leaf.Domain → ℕ}
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (flatModelStage1Comp (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) w T_A qFuel₁ p_A R ws dfltCtx))
      (fun q => liftPred (fun t => (hybChainOfSum w ℓ Pt W_leaf t).isSome) q = true) 0 :=
  flatLiftStage1_noChain_adv _ _

/-- Stage-1 `flatModelPrologue_coin` makes `0` chain (`SessPrim`) queries. -/
theorem flatModelProl_noChain_coin {ιG ιT : Type}
    {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A w T_A qFuel₁ : ℕ}
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ))
        (flatModelStage1Comp (hybLiftMP_coin (Pt := Pt) w ℓ) w T_A qFuel₁ p_A R ws dfltCtx))
      (fun q => liftPred (fun t => (hybChainOfId w ℓ Pt t).isSome) q = true) 0 :=
  flatLiftStage1_noChain_coin _ _

section WithModelSpec

variable {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  {Pt : Type} [BitCodec Pt]
  {ℓ r_A K w slotWords T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot
    nChMax n_sess nAns_sess : ℕ}
  {ans_A : G.Domain → ℕ}
  {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
  {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
  {kindOf : G.Domain → Fin K} {counts : Fin K → ℕ}
  {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256}
  {ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
    Unit PrefixCtx Bool Unit Bool Bool}
  {dfltCtx : PrefixCtx} {flip : Bool}
  {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}

/-- Shared adversary `.query` extraction helper producing `FlatModelPausedAdvOKAt`. -/
private theorem adv_paused_ok_of_query
    {fuelA : ℕ} {rem : Fin K → ℕ} {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A}
    (hw0 : 0 < w) (hLawG : LawfulBitCodec G.Domain)
    (hp : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hH : ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < 2 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (fuelA + 1) c_A)
    (hC : ramCanonQueriesWhere G w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A ans_A (fuelA + 1) c_A)
    (hK : RAMKindBudgetAt G w p_A T_A ans_A kindOf (fuelA + 1) rem c_A) :
    ∃ (_ : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A)
      (_ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
      (gq : G.Domain),
      BitCodec.decode (α := G.Domain)
        (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, []) ∧
      (BitCodec.encode gq).length ≤ n_A ∧ 0 < rem (kindOf gq) ∧
      FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq
        c_A fuelA ptr len outR outLen (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) := by
  obtain ⟨hPre, hFit, gq, hDec, hLen, hStep⟩ := adv_query_step_next hw0 hp hH hC hLawG
  obtain ⟨hRemPos, hKindNext⟩ := ramKindBudgetAt_step_query hK hp hPre hFit hDec
  exact ⟨hPre, hFit, gq, hDec, hLen, hRemPos, fun ans hShort =>
    let ⟨hF1, hF2, hT1, hOutIn, hHN, hCN⟩ := hStep ans hShort
    ⟨hF1, hF2, hT1, hOutIn, hHN, hCN, hKindNext ans hShort hF1 hF2 hT1⟩⟩

/-- Stage-1 raw computation `flatModelStage1Raw` makes `0` `SessGA` queries under `restrictAnsAt`. -/
theorem flatModelStage1Raw_zero_inr
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatModelStage1Raw w T_A qFuel₁ p_A R ws dfltCtx))
      flatSessPred 0 := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hCD0 : ∀ fuel rem tRem qPRem wPRem snap b, InvPre fuel rem tRem qPRem wPRem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD snap [b] >>=
            fun p => pure (decodeOrDefault dfltCtx p.1, (FlatModelMid.done b p.2 : FlatModelMid G r_A R.r))))
        flatSessPred 0 := fun fuel rem tRem qPRem wPRem snap b hI => by
    rw [simulateQ_bind]
    exact isQueryBoundP_bind_zero_left
      (isQueryBoundP_sess_zero_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess
        (S.hCD fuel rem tRem qPRem wPRem snap b hI).1 (S.hCD fuel rem tRem qPRem wPRem snap b hI).2)
      (fun _ _ => by simp [simulateQ_pure])
  have hLoop : ∀ fuelA qFuel rem tRem qPRem wPRem (c_A : RAMCfg r_A) (snap : RAMSnapshot R.r),
      ramCanonQueriesWhere G w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A →
      InvPre qFuel rem tRem qPRem wPRem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatModelStage1Loop w T_A p_A R (stepFuel w R.tPre R.tPreK ws.game) ws.game.decR dfltCtx
            fuelA c_A qFuel snap))
        flatSessPred 0 := by
    intro fuelA; induction fuelA with
    | zero => intro _ _ _ _ _ _ _ _ _ _; simp [flatModelStage1Loop, simulateQ_pure]
    | succ fuelA ih =>
        intro qFuel rem tRem qPRem wPRem c_A snap hC hK hI
        unfold flatModelStage1Loop
        cases hp : p_A[c_A.pc]? with
        | none =>
            have hSt : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A = pure .fault := by
              unfold ramStepWithin ramStep; simp [hp]
            rw [hSt, pure_bind]; simp [simulateQ_pure]
        | some instr =>
            cases instr with
            | query ptr len outR outLen =>
                dsimp only
                by_cases hPre : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A
                · simp only [hPre, ↓reduceIte]
                  by_cases hFit : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len))
                  · simp only [hFit, ↓reduceIte]
                    cases hDec : BitCodec.decode (α := G.Domain)
                        (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) with
                    | none => simp [simulateQ_pure]
                    | some qrem =>
                        rcases qrem with ⟨gq, remQ⟩
                        obtain ⟨_, hUnpEq, _, hCanonNext⟩ :=
                          ramCanonQueriesAt_at_query S.hLawG hC hp hPre hFit hDec
                        have hGQLen : (BitCodec.encode gq).length ≤ n_A := by
                          have := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
                          rw [hUnpEq] at this; omega
                        obtain ⟨hRemPos, hKindNext⟩ := ramKindBudgetAt_step_query hK hp hPre hFit hDec
                        cases qFuel with
                        | zero => exact hCD0 0 rem tRem qPRem wPRem snap false hI
                        | succ qFuel' =>
                            rw [simulateQ_bind]
                            obtain ⟨hPreH, hPreC⟩ := S.hPre qFuel' rem tRem qPRem wPRem snap gq hI hRemPos hGQLen
                            refine isQueryBoundP_bind_zero_left
                              (isQueryBoundP_sess_zero_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess hPreH hPreC)
                              fun ⟨outBits, snap'⟩ hres => ?_
                            obtain ⟨_, _, _, _, hP⟩ := support_evalRAMPhase_of_haltsFlat hPreH (outBits, snap') hres
                            cases outBits with
                            | nil => simp [simulateQ_pure]
                            | cons b0 tl =>
                                cases b0 with
                                | true => simp [simulateQ_pure]
                                | false =>
                                    obtain ⟨hRLen, hPairEnc, hInvNext⟩ := hP.2.2.2.2
                                    have hShortA := shortAnsAt_of_pair_encode_append (ansG := ans_A) hRLen hPairEnc
                                    dsimp only; split_ifs with hF1 hT1
                                    · exact ih qFuel' _ _ _ _ _ snap'
                                        (hCanonNext _ hShortA hF1.1 hF1.2 hT1)
                                        (hKindNext _ hShortA hF1.1 hF1.2 hT1) hInvNext
                                    · exact hCD0 _ _ _ _ _ snap' false hInvNext
                                    · exact hCD0 _ _ _ _ _ snap' false hInvNext
                  · simp only [hFit, ↓reduceIte, simulateQ_pure, isQueryBoundP_pure]
                · simp only [hPre, ↓reduceIte, simulateQ_pure, isQueryBoundP_pure]
            | _ =>
                have hNoQ : ∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen) := by
                  intro _ _ _ _; rw [hp]; simp
                refine isQueryBoundP_ramStepWithin_nonquery_transfer G (ans₁ := ans_A) (by intro u h; simp at h) hNoQ fun st hInG => ?_
                cases st with
                | fault => simp [simulateQ_pure]
                | halt _ _ => exact hCD0 _ _ _ _ _ snap _ hI
                | next c_A' =>
                    exact ih qFuel rem tRem qPRem wPRem c_A' snap (hC.2 (.next c_A') hInG)
                      (ramKindBudgetAt_step_nonquery hK hNoQ hInG) hI
  unfold flatModelStage1Raw; rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left
    (isQueryBoundP_sess_zero_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess S.hInit.1 S.hInit.2)
    fun ⟨_, snap₀⟩ hres => ?_
  obtain ⟨_, _, _, _, hP0⟩ := support_evalRAMPhase_of_haltsFlat S.hInit.1 (_, snap₀) hres
  cases hLA : ramLoad w (RAMSnapshot.empty r_A) [] with
  | none => simp [simulateQ_pure]
  | some c_A0 => exact hLoop T_A qFuel₁ counts _ _ _ c_A0 snap₀ (S.hAdvCanon c_A0 hLA) (S.hAdvKind c_A0 hLA) hP0.2.2.2.2

private theorem flatModelStage2Loop_mprimQB
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin) :
    ∀ fuelA qFuel rem tRem qPRem wPRem (c_A : RAMCfg r_A) (snap : RAMSnapshot R.r),
      ramCanonQueriesWhere G w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A →
      InvPost qFuel rem tRem qPRem wPRem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatModelStage2Loop w T_A p_A R (stepFuel w R.tPost R.tPostK ws.game) ws.game.decR
            flip fuelA c_A qFuel snap))
        flatMPrimPred qPRem := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hFinQB : ∀ tRem qPRem wPRem snap b, InvFin tRem qPRem wPRem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap [b, flip] >>=
            fun p => pure (decodeOrDefault false p.1)))
        flatMPrimPred qPRem := fun tRem qPRem wPRem snap b hIF => by
    rw [simulateQ_bind]
    exact isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess S.hShortNEMPrim
      S.hShortNESess (S.hFin tRem qPRem wPRem snap b hIF).1 (S.hFin tRem qPRem wPRem snap b hIF).2
      (fun p => pure (decodeOrDefault false p.1)) fun _ _ _ qP _ _ hP => ⟨hP.2.1, by simp⟩
  intro fuelA; induction fuelA with
  | zero => intro _ _ _ _ _ _ snap _ _ hI; exact hFinQB _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hI)
  | succ fuelA ih =>
      intro qFuel rem tRem qPRem wPRem c_A snap hC hK hI
      unfold flatModelStage2Loop
      cases hp : p_A[c_A.pc]? with
      | none =>
          have hSt : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A = pure .fault := by
            unfold ramStepWithin ramStep; simp [hp]
          rw [hSt, pure_bind]; exact hFinQB _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hI)
      | some instr =>
          cases instr with
          | query ptr len outR outLen =>
              dsimp only
              by_cases hPre : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A
              · simp only [hPre, ↓reduceIte]
                by_cases hFit : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len))
                · simp only [hFit, ↓reduceIte]
                  cases hDec : BitCodec.decode (α := G.Domain)
                      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) with
                  | none => exact hFinQB _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hI)
                  | some qrem =>
                      rcases qrem with ⟨gq, remQ⟩
                      obtain ⟨_, hUnpEq, _, hCanonNext⟩ :=
                        ramCanonQueriesAt_at_query S.hLawG hC hp hPre hFit hDec
                      have hGQLen : (BitCodec.encode gq).length ≤ n_A := by
                        have := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
                        rw [hUnpEq] at this; omega
                      obtain ⟨hRemPos, hKindNext⟩ := ramKindBudgetAt_step_query hK hp hPre hFit hDec
                      cases qFuel with
                      | zero => exact hFinQB _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hI)
                      | succ qFuel' =>
                          rw [simulateQ_bind]
                          obtain ⟨hPostH, hPostC⟩ := S.hPost qFuel' rem tRem qPRem wPRem snap gq hI hRemPos hGQLen
                          refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess
                            S.hShortNEMPrim S.hShortNESess hPostH hPostC _ fun respBits snap' tU qP _ wP hP => ?_
                          refine ⟨hP.2.1, ?_⟩
                          cases respBits with
                          | nil => simp [simulateQ_pure]
                          | cons b0 tl =>
                              rcases hP.2.2.2 with hNil | ⟨hRLen, hPairEnc, hInvNext⟩
                              · cases hNil
                              · have hShortA := shortAnsAt_of_pair_encode_append (ansG := ans_A) hRLen hPairEnc
                                dsimp only; split_ifs with hF1 hT1
                                · exact ih qFuel' _ _ _ _ _ snap'
                                    (hCanonNext _ hShortA hF1.1 hF1.2 hT1)
                                    (hKindNext _ hShortA hF1.1 hF1.2 hT1) hInvNext
                                · exact hFinQB _ _ _ snap' false (S.hPostToFin _ _ _ _ _ _ hInvNext)
                                · exact hFinQB _ _ _ snap' false (S.hPostToFin _ _ _ _ _ _ hInvNext)
                · simp only [hFit, ↓reduceIte]; exact hFinQB _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hI)
              · simp only [hPre, ↓reduceIte]; exact hFinQB _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hI)
          | _ =>
              have hNoQ : ∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen) := by
                intro _ _ _ _; rw [hp]; simp
              refine isQueryBoundP_ramStepWithin_nonquery_transfer G (ans₁ := ans_A) (by intro u h; simp at h) hNoQ fun st hInG => ?_
              cases st with
              | fault => exact hFinQB _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hI)
              | halt _ _ => exact hFinQB _ _ _ snap _ (S.hPostToFin _ _ _ _ _ _ hI)
              | next c_A' =>
                  exact ih qFuel rem tRem qPRem wPRem c_A' snap (hC.2 (.next c_A') hInG)
                    (ramKindBudgetAt_step_nonquery hK hNoQ hInG) hI

private theorem flatModelStage2Raw_mprimQB_done
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    {tRem qPRem wPRem : ℕ} (ctx : PrefixCtx) (b : Bool) (snap₂ : RAMSnapshot R.r)
    (hqLe : qPRem ≤ Q_P_tot) (hInv : InvDone tRem qPRem wPRem snap₂) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
          InvPaused InvDone (ctx, .done b snap₂)))
      flatMPrimPred qPRem := by
  unfold flatModelStage2Raw; dsimp only
  have hEx : ∃ tR qP wP, qP ≤ Q_P_tot ∧ InvDone tR qP wP snap₂ := ⟨tRem, qPRem, wPRem, hqLe, hInv⟩
  simp only [hEx, ↓reduceIte, simulateQ_bind]
  have hIF := S.hDoneToFin _ _ _ _ hInv
  exact isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess S.hShortNEMPrim
    S.hShortNESess (S.hFin _ _ _ snap₂ b hIF).1 (S.hFin _ _ _ snap₂ b hIF).2
    (fun p => pure (decodeOrDefault false p.1)) fun _ _ _ qP _ _ hP => ⟨hP.2.1, by simp⟩

private theorem flatModelStage2Raw_mprimQB_paused
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    {tRem qPRem wPRem fuelA k : ℕ} {rem : Fin K → ℕ}
    (ctx : PrefixCtx) (gq : G.Domain) (snap₂ : RAMSnapshot R.r) (c_A : RAMCfg r_A)
    (ptr len outR outLen : Fin r_A)
    (hqLe : qPRem ≤ Q_P_tot) (hInv : InvPaused gq rem tRem qPRem wPRem snap₂)
    (hAdvOK : FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rem) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
          InvPaused InvDone (ctx, .paused gq snap₂ c_A fuelA ptr len outR outLen k)))
      flatMPrimPred qPRem := by
  unfold flatModelStage2Raw; dsimp only
  have hEx : ∃ rm tR qP wP, qP ≤ Q_P_tot ∧ InvPaused gq rm tR qP wP snap₂ ∧
      FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rm :=
    ⟨rem, tRem, qPRem, wPRem, hqLe, hInv, hAdvOK⟩
  simp only [hEx, ↓reduceIte, simulateQ_bind]
  obtain ⟨hResH, hResC⟩ := S.hRes gq rem tRem qPRem wPRem snap₂ hInv
  refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess S.hShortNEMPrim
    S.hShortNESess hResH hResC _ fun respBits snap' tU qP _ wP hP => ?_
  refine ⟨hP.2.1, ?_⟩
  cases respBits with
  | nil => simp [simulateQ_pure]
  | cons b0 tl =>
      rcases hP.2.2.2 with hNil | ⟨hRLen, hPairEnc, hInvPost⟩
      · cases hNil
      · have hShortA := shortAnsAt_of_pair_encode_append (ansG := ans_A) hRLen hPairEnc
        obtain ⟨hF1, hF2, hT1, _, _, hCNext, hKNext⟩ := hAdvOK _ hShortA
        dsimp only; simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
        exact flatModelStage2Loop_mprimQB S fuelA qFuel₂ rem (tRem - tU) (qPRem - qP) (wPRem - wP) _ snap'
          hCNext hKNext hInvPost

private theorem flatModelStage12_mprimQB
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatModelStage1Raw w T_A qFuel₁ p_A R ws dfltCtx >>= fun o =>
          flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
            InvPaused InvDone o))
      flatMPrimPred Q_P_tot := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hCD12 : ∀ fuel rem tRem qPRem wPRem snap b, qPRem ≤ Q_P_tot → InvPre fuel rem tRem qPRem wPRem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          ((evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD snap [b] >>=
              fun p => pure (decodeOrDefault dfltCtx p.1, FlatModelMid.done b p.2)) >>=
            fun o => flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
              InvPaused InvDone o))
        flatMPrimPred qPRem := fun fuel rem tRem qPRem wPRem snap b hqLe hI => by
    rw [bind_assoc, simulateQ_bind]
    obtain ⟨hCDH, hCDC⟩ := S.hCD fuel rem tRem qPRem wPRem snap b hI
    refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess S.hShortNEMPrim
      S.hShortNESess hCDH hCDC _ fun _ snap' _ qP _ _ hP => ?_
    simp only [pure_bind]
    exact ⟨hP.2.2.1, flatModelStage2Raw_mprimQB_done S _ b snap' (by omega) hP.2.2.2.2.2⟩
  have hLoop : ∀ fuelA qFuel rem tRem qPRem wPRem (c_A : RAMCfg r_A) (snap : RAMSnapshot R.r),
      qPRem ≤ Q_P_tot →
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < 2 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A →
      InvPre qFuel rem tRem qPRem wPRem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatModelStage1Loop w T_A p_A R (stepFuel w R.tPre R.tPreK ws.game) ws.game.decR dfltCtx
            fuelA c_A qFuel snap >>= fun o =>
            flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
              InvPaused InvDone o))
        flatMPrimPred qPRem := by
    intro fuelA; induction fuelA with
    | zero => intro _ _ _ _ _ _ _ _ hH _ _ _; exact False.elim hH
    | succ fuelA ih =>
        intro qFuel rem tRem qPRem wPRem c_A snap hqLe hH hC hK hI
        obtain ⟨instr, hp⟩ := pc_isSome_of_noFault G (hH.2.2.2.2.2 .fault)
        unfold flatModelStage1Loop; rw [hp]
        cases instr with
        | query ptr len outR outLen =>
            dsimp only
            obtain ⟨hPre, hFit, gq, hDec, hGQLen, hRemPos, hAdvNext⟩ :=
              adv_paused_ok_of_query hw0 S.hLawG hp hH hC hK
            simp only [hPre, hFit, hDec, ↓reduceIte]
            cases qFuel with
            | zero => exact hCD12 0 rem tRem qPRem wPRem snap false hqLe hI
            | succ qFuel' =>
                rw [bind_assoc, simulateQ_bind]
                obtain ⟨hPreH, hPreC⟩ := S.hPre qFuel' rem tRem qPRem wPRem snap gq hI hRemPos hGQLen
                refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess
                  S.hShortNEMPrim S.hShortNESess hPreH hPreC _ fun outBits snap' tU qP _ wP hP => ?_
                refine ⟨hP.2.2.1, ?_⟩
                cases outBits with
                | nil => simp [pure_bind, flatModelStage2Raw, simulateQ_pure]
                | cons b0 tl =>
                    cases b0 with
                    | true =>
                        simp only [pure_bind]
                        exact flatModelStage2Raw_mprimQB_paused S _ gq snap' c_A ptr len outR outLen
                          (by omega) hP.2.2.2.2.2.2 hAdvNext
                    | false =>
                        obtain ⟨hRLen, hPairEnc, hInvNext⟩ := hP.2.2.2.2
                        have hShortA := shortAnsAt_of_pair_encode_append (ansG := ans_A) hRLen hPairEnc
                        obtain ⟨hF1, hF2, hT1, _, hHNext, hCNext, hKNext⟩ := hAdvNext _ hShortA
                        dsimp only; simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
                        exact ih qFuel' _ _ _ _ _ snap' (by omega) hHNext hCNext hKNext hInvNext
        | _ =>
            have hNoQ : ∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen) := by
              intro _ _ _ _; rw [hp]; simp
            rw [bind_assoc]
            refine isQueryBoundP_ramStepWithin_nonquery_transfer G (ans₁ := ans_A) (by intro u h; simp at h) hNoQ fun st hInG => ?_
            have hHN := hH.2.2.2.2.2 st hInG
            cases st with
            | fault => exact False.elim hHN
            | halt _ _ => exact hCD12 _ _ _ _ _ snap _ hqLe hI
            | next c_A' =>
                exact ih qFuel rem tRem qPRem wPRem c_A' snap hqLe hHN (hC.2 (.next c_A') hInG)
                  (ramKindBudgetAt_step_nonquery hK hNoQ hInG) hI
  unfold flatModelStage1Raw; rw [bind_assoc, simulateQ_bind]
  refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess S.hShortNEMPrim
    S.hShortNESess S.hInit.1 S.hInit.2 _ fun _ snap₀ tU qP _ wP hP => ?_
  refine ⟨hP.2.2.1, ?_⟩
  obtain ⟨c_A0, hLA, hHA0⟩ := S.hAdvHalts
  rw [hLA]
  exact hLoop T_A qFuel₁ counts (T_R_tot - tU) (Q_P_tot - qP) (W_P_tot - wP) c_A0 snap₀ (by omega)
    hHA0 (S.hAdvCanon c_A0 hLA) (S.hAdvKind c_A0 hLA) hP.2.2.2.2

/-- End-to-end challenger prefix query bound (`Q_P_tot`) for `flatModelStage1Comp >>= K`. -/
theorem flatModelProl_prefixQueries_le_adv {ιL : Type} {W_leaf : OracleSpec.{0, 0} ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    {γ : Type}
    (K : FlatModelCtx G r_A R.r → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) γ)
    (hK : ∀ o q_sub,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
          InvPaused InvDone o)) flatMPrimPred q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) bChal)) (K o))
        (flatPrefPredSum w ℓ Pt W_leaf) q_sub) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) bChal))
        (flatModelStage1Comp (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) w T_A qFuel₁ p_A R ws dfltCtx >>= K))
      (flatPrefPredSum w ℓ Pt W_leaf) Q_P_tot :=
  isQueryBoundP_flatLiftStage1ToOut_bind_adv W_leaf _ _ _ K
    (flatModelStage1Raw_zero_inr S) (flatModelStage12_mprimQB S) hK

/-- End-to-end PRG coin prefix query bound (`Q_P_tot`) for `flatModelStage1Comp >>= K`. -/
theorem flatModelProl_prefixQueries_le_coin
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    {γ : Type}
    (K : FlatModelCtx G r_A R.r → OracleComp (unifSpec + HybS0 w ℓ Pt) γ)
    (hK : ∀ o q_sub,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
          InvPaused InvDone o)) flatMPrimPred q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt)
        (hybS0CapBudget (Pt := Pt) w ℓ)) (K o)) (flatPrefPredCoin w ℓ Pt) q_sub) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ))
        (flatModelStage1Comp (hybLiftMP_coin (Pt := Pt) w ℓ) w T_A qFuel₁ p_A R ws dfltCtx >>= K))
      (flatPrefPredCoin w ℓ Pt) Q_P_tot :=
  isQueryBoundP_flatLiftStage1ToOut_bind_coin _ _ _ K
    (flatModelStage1Raw_zero_inr S) (flatModelStage12_mprimQB S) hK

end WithModelSpec
end ModelQueryBounds

/-! ## §2B. Syntactic Long-Query Clamping & Predicate-Guarded Answer Equivalence -/

section FlatAbortLongQueries

/-- Syntactically aborts (returning `dflt`) any `G`-query whose bit-encoding exceeds `n` bits. -/
@[expose] def flatAbortLongQueries {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {α : Type} (n : ℕ) (dflt : α) (mx : OracleComp (unifSpec + G) α) :
    OracleComp (unifSpec + G) α :=
  OracleComp.construct (C := fun _ => OracleComp (unifSpec + G) α)
    (fun a => pure a)
    (fun q _ rec => match q with
      | .inl u => (OracleSpec.query (spec := unifSpec + G) (.inl u) :
          OracleComp (unifSpec + G) (Fin (u + 1))) >>= rec
      | .inr gq =>
          if (BitCodec.encode gq).length ≤ n then
            (OracleSpec.query (spec := unifSpec + G) (.inr gq) :
              OracleComp (unifSpec + G) (G.Range gq)) >>= rec
          else pure dflt)
    mx

/-- `flatAbortLongQueries n dflt mx` syntactically satisfies `AllGameQueriesFit n`. -/
theorem allGameQueriesFit_flatAbortLongQueries {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {α : Type} (n : ℕ) (dflt : α) (mx : OracleComp (unifSpec + G) α) :
    AllGameQueriesFit n (flatAbortLongQueries n dflt mx) := by
  induction mx using OracleComp.inductionOn with
  | pure _ => simp [flatAbortLongQueries, AllGameQueriesFit]
  | query_bind q mx ih =>
      rcases q with u | gq
      · simp only [flatAbortLongQueries, OracleComp.construct_query_bind, AllGameQueriesFit]
        exact fun v => ih v
      · simp only [flatAbortLongQueries, OracleComp.construct_query_bind]
        by_cases h : (BitCodec.encode gq).length ≤ n
        · simp only [h, ↓reduceIte, AllGameQueriesFit]; exact ⟨h, fun a => ih a⟩
        · simp only [h, ↓reduceIte, AllGameQueriesFit, OracleComp.construct_pure]

/-- `flatAbortLongQueries` preserves any `IsQueryBoundP` bound. -/
theorem isQueryBoundP_flatAbortLongQueries {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] {α : Type} (n : ℕ) (dflt : α)
    {P : (unifSpec + G).Domain → Prop} [DecidablePred P] {q : ℕ}
    (mx : OracleComp (unifSpec + G) α) (h : IsQueryBoundP mx P q) :
    IsQueryBoundP (flatAbortLongQueries n dflt mx) P q := by
  induction mx using OracleComp.inductionOn generalizing q with
  | pure _ => simp [flatAbortLongQueries]
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rcases t with u | gq
      · simp only [flatAbortLongQueries, OracleComp.construct_query_bind]
        rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun v => ih v (h.2 v)⟩
      · simp only [flatAbortLongQueries, OracleComp.construct_query_bind]
        by_cases hLen : (BitCodec.encode gq).length ≤ n
        · simp only [hLen, ↓reduceIte]; rw [isQueryBoundP_query_bind_iff]
          exact ⟨h.1, fun a => ih a (h.2 a)⟩
        · simp only [hLen, ↓reduceIte, isQueryBoundP_pure]

/-- `simulateQ (simPrimAdv impl G) (capInrChal q X)` unconditionally makes `≤ q` `G`-queries. -/
theorem isQueryBoundP_simPrimAdv_capInrChal {ιP ιG : Type}
    {Prim : OracleSpec.{0, 0} ιP} {G : OracleSpec.{0, 0} ιG}
    (impl : QueryImpl Prim ProbComp) (q : ℕ)
    (X : OracleComp (unifSpec + (Prim + G)) Bool) :
    IsQueryBoundP (simulateQ (simPrimAdv impl G) (capInrChal q X))
      (fun t => t.isRight = true) q := by
  induction X using OracleComp.inductionOn generalizing q with
  | pure _ => simp [capInrChal, simulateQ_pure]
  | query_bind t mx ih =>
      rcases t with u | (pq | gq)
      · change IsQueryBoundP (simulateQ (simPrimAdv impl G)
          ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inl u) :
            OracleComp (unifSpec + (Prim + G)) _) >>= fun v => capInrChal q (mx v))) _ q
        rw [simulateQ_bind, simulateQ_spec_query]
        change IsQueryBoundP ((OracleSpec.query (spec := unifSpec + G) (.inl u) :
          OracleComp (unifSpec + G) _) >>= _) _ q
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun v => by simpa using ih v q⟩
      · change IsQueryBoundP (simulateQ (simPrimAdv impl G)
          ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inr (.inl pq)) :
            OracleComp (unifSpec + (Prim + G)) _) >>= fun a => capInrChal q (mx a))) _ q
        rw [simulateQ_bind, simulateQ_spec_query]; simp only [simPrimAdv, ← liftComp_eq_liftM]
        exact isQueryBoundP_bind_zero_left (isQueryBoundP_liftComp_unif_zero (impl pq)) fun a _ => ih a q
      · cases q with
        | zero => simp [capInrChal, simulateQ_pure]
        | succ q' =>
            change IsQueryBoundP (simulateQ (simPrimAdv impl G)
              ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inr (.inr gq)) :
                OracleComp (unifSpec + (Prim + G)) _) >>= fun a => capInrChal q' (mx a))) _ (q' + 1)
            rw [simulateQ_bind, simulateQ_spec_query]
            change IsQueryBoundP ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
              OracleComp (unifSpec + G) _) >>= _) _ (q' + 1)
            rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inr (Nat.succ_pos q'), fun a => by simpa using ih a q'⟩

/-- `hybImpl MP` produces `hybS0CapBudget w ℓ`-short answers on every `HybS0 w ℓ Pt` query. -/
theorem hybImpl_shortAnsAt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] {w ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) :
    AnswersFitAt (hybS0CapBudget (Pt := Pt) w ℓ) (hybImpl (w := w) MP) := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  have hSp := sessPrimImpl_shortAnsAt_allCapBudget (ℓ := ℓ) (Pt := Pt) hPtLe
    MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam
  rintro (pq | spq) a ha
  · rcases pq with ⟨p | p⟩
    · exact (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) (.inl p) a).2 (hMp (.inl p) a ha)
    · exact (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) (.inr p) a).2 (hMp (.inr p) a ha)
  · exact (shortAnsAt_sum_inr_iff _ _ spq a).2 (hSp spq a ha)

/-- `flatAbortLongQueries n_G dflt` is a no-op under `eqOnAnsAt ansG` whenever `X` satisfies
`AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred X` and `impl` fits `bPrim`. -/
theorem eqOnAnsAt_flatAbortLongQueries_of_shortWhere {ιP ιG : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (impl : QueryImpl Prim ProbComp)
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    (hImpl : AnswersFitAt bPrim impl) {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (Prim + G)) α)
    (hShort : AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred X) :
    eqOnAnsAt (spec := G) ansG
      (simulateQ (simPrimAdv impl G) X)
      (flatAbortLongQueries n_G dflt (simulateQ (simPrimAdv impl G) X)) := by
  have hAbortLift : ∀ {β : Type} (u : ProbComp β) (k : β → OracleComp (unifSpec + G) α),
      flatAbortLongQueries n_G dflt (liftComp u (unifSpec + G) >>= k) =
        liftComp u (unifSpec + G) >>= fun b => flatAbortLongQueries n_G dflt (k b) := by
    intro β u k
    induction u using OracleComp.inductionOn with
    | pure b => simp
    | query_bind n mu ihu =>
        change flatAbortLongQueries n_G dflt ((OracleSpec.query (spec := unifSpec + G) (.inl n) :
          OracleComp (unifSpec + G) _) >>= fun v => liftComp (mu v) (unifSpec + G) >>= k) = _
        simp only [flatAbortLongQueries, OracleComp.construct_query_bind]
        exact bind_congr fun v => ihu v
  induction X using OracleComp.inductionOn with
  | pure a => simp [eqOnAnsAt, flatAbortLongQueries, simulateQ_pure]
  | query_bind q mx ih =>
      rcases q with u | (pq | gq)
      · unfold eqOnAnsAt
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, flatAbortLongQueries,
          OracleComp.construct_query_bind, restrictAnsAt]
        exact bind_congr fun v => ih v (hShort v)
      · unfold eqOnAnsAt
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, ← liftComp_eq_liftM]
        rw [hAbortLift, simulateQ_bind]
        refine oracleComp_bind_congr_support _ _ _ fun a ha => ?_
        rw [simulateQ_restrictAnsAt_liftComp_unif, support_liftComp] at ha
        exact ih a (hShort a (hImpl pq a ha))
      · obtain ⟨_, hLen, hCont⟩ := hShort
        have hSim : simulateQ (simPrimAdv impl G)
              ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inr (.inr gq)) :
                OracleComp (unifSpec + (Prim + G)) _) >>= mx) =
            (OracleSpec.query (spec := unifSpec + G) (.inr gq) :
              OracleComp (unifSpec + G) _) >>= fun a => simulateQ (simPrimAdv impl G) (mx a) := by
          simp [simulateQ_bind, simPrimAdv]
        unfold eqOnAnsAt; rw [hSim]
        simp only [flatAbortLongQueries, OracleComp.construct_query_bind, hLen, ↓reduceIte,
          simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
          Function.comp_apply, pure_bind]
        exact bind_congr fun (a : { x : G.Range gq // ShortAnsAt G ansG gq x }) => ih a.1 (hCont a.1 a.2)

/-- Monotonicity from `eqOnAnsAt ansB` to `eqOnAnsPred P` whenever `P` implies `ShortAnsAt ansB`. -/
theorem eqOnAnsPred_of_eqOnAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansB : spec.Domain → ℕ} {P : (q : spec.Domain) → spec.Range q → Prop}
    (hSub : ∀ q a, P q a → ShortAnsAt spec ansB q a)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    (hEq : eqOnAnsAt (spec := spec) ansB oa₁ oa₂) :
    eqOnAnsPred (spec := spec) P oa₁ oa₂ := by
  let emb : QueryImpl (unifSpec + specAnsAt spec ansB)
      (OracleComp (unifSpec + specAnsPred spec P))
    | .inl u => (OracleSpec.query (spec := unifSpec + specAnsPred spec P) (.inl u) :
        OracleComp (unifSpec + specAnsPred spec P) (unifSpec.Range u))
    | .inr q => (fun a => ⟨a.1, hSub q a.1 a.2⟩) <$>
        (OracleSpec.query (spec := unifSpec + specAnsPred spec P) (.inr q) :
          OracleComp (unifSpec + specAnsPred spec P) { a : spec.Range q // P q a })
  have hComp : ∀ (oa : OracleComp (unifSpec + spec) α),
      simulateQ emb (simulateQ (restrictAnsAt (spec := spec) ansB) oa) =
        simulateQ (restrictAnsPred (spec := spec) P) oa := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure a => simp [simulateQ_pure]
    | query_bind q mx ih =>
        rcases q with u | gq
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, restrictAnsPred, emb]
          exact bind_congr fun v => ih v
        · change simulateQ emb
              ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inr gq) :
                  OracleComp (unifSpec + specAnsAt spec ansB) _) >>=
                fun a => simulateQ (restrictAnsAt (spec := spec) ansB) (mx a.1)) =
            ((OracleSpec.query (spec := unifSpec + specAnsPred spec P) (.inr gq) :
                OracleComp (unifSpec + specAnsPred spec P) _) >>=
              fun a => simulateQ (restrictAnsPred (spec := spec) P) (mx a.1))
          rw [simulateQ_bind, simulateQ_spec_query]
          simp only [emb, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
          exact bind_congr fun a => ih a.1
  unfold eqOnAnsPred; rw [← hComp oa₁, ← hComp oa₂]; unfold eqOnAnsAt at hEq; rw [hEq]

/-- General `eqOnAnsPred` version of `eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP`. -/
theorem eqOnAnsPred_simPrimAdv_capInrChal_of_isQueryBoundP {ι₀ ιW : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {W_leaf : OracleSpec.{0, 0} ιW}
    (s0Impl : QueryImpl S₀ ProbComp) {P : (q : W_leaf.Domain) → W_leaf.Range q → Prop}
    {fuel : ℕ} {oa : OracleComp (unifSpec + (S₀ + W_leaf)) Bool}
    (hQB : IsQueryBoundP
      (simulateQ (restrictAnsPred (spec := W_leaf) P) (simulateQ (simPrimAdv s0Impl W_leaf) oa))
      (fun q => q.isRight = true) fuel) :
    eqOnAnsPred (spec := W_leaf) P
      (simulateQ (simPrimAdv s0Impl W_leaf) (capInrChal fuel oa))
      (simulateQ (simPrimAdv s0Impl W_leaf) oa) := by
  let S_W := unifSpec + specAnsPred W_leaf P
  let capRes : ℕ → OracleComp S_W Bool → OracleComp S_W Bool := fun st Y =>
    OracleComp.construct (C := fun _ => ℕ → OracleComp S_W Bool) (fun b _ => pure b)
      (fun q _ rec k => match q with
        | .inl u => (OracleSpec.query (spec := S_W) (.inl u) : OracleComp S_W _) >>= fun r => rec r k
        | .inr wq => match k with
            | 0 => pure false
            | k' + 1 => (OracleSpec.query (spec := S_W) (.inr wq) : OracleComp S_W _) >>= fun a => rec a k')
      Y st
  have hSubLift : ∀ {β : Type} (u : ProbComp β) (k : β → OracleComp S_W Bool) (st : ℕ),
      capRes st (simulateQ (restrictAnsPred (spec := W_leaf) P)
          (liftM u : OracleComp (unifSpec + W_leaf) β) >>= k) =
        simulateQ (restrictAnsPred (spec := W_leaf) P)
          (liftM u : OracleComp (unifSpec + W_leaf) β) >>= fun x => capRes st (k x) := by
    intro β u; rw [← liftComp_eq_liftM]
    induction u using OracleComp.inductionOn with
    | pure _ => intro k st; simp [capRes]
    | query_bind n mu ihu =>
        intro k st; simp only [liftComp_bind, liftComp_query, simulateQ_bind, bind_assoc]
        change capRes st ((OracleSpec.query (spec := S_W) (.inl n) : OracleComp S_W _) >>= _) = _
        dsimp only [capRes]; simp only [OracleComp.construct_query_bind]
        exact bind_congr fun r => ihu r k st
  have hComm : ∀ (st : ℕ) (X : OracleComp (unifSpec + (S₀ + W_leaf)) Bool),
      simulateQ (restrictAnsPred (spec := W_leaf) P) (simulateQ (simPrimAdv s0Impl W_leaf) (capInrChal st X)) =
      capRes st (simulateQ (restrictAnsPred (spec := W_leaf) P) (simulateQ (simPrimAdv s0Impl W_leaf) X)) := by
    intro st X; induction X using OracleComp.inductionOn generalizing st with
    | pure _ => rfl
    | query_bind q mx ih =>
        rcases q with u | (pq | wq)
        · dsimp only [capInrChal]
          simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
            simPrimAdv, restrictAnsPred]
          change _ = capRes st ((OracleSpec.query (spec := S_W) (.inl u) : OracleComp S_W _) >>= _)
          dsimp only [capRes]; simp only [OracleComp.construct_query_bind]
          exact bind_congr fun r => ih r st
        · dsimp only [capInrChal]
          simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, simPrimAdv]
          rw [hSubLift (s0Impl pq) _ st]; exact bind_congr fun a => ih a st
        · cases st with
          | zero =>
              dsimp only [capInrChal]
              simp only [OracleComp.construct_query_bind, simulateQ_pure, simulateQ_bind,
                simulateQ_spec_query, simPrimAdv, restrictAnsPred, bind_map_left]
              change pure false = capRes 0 ((OracleSpec.query (spec := S_W) (.inr wq) : OracleComp S_W _) >>= _)
              dsimp only [capRes]; simp only [OracleComp.construct_query_bind]
          | succ st' =>
              dsimp only [capInrChal]
              simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
                simPrimAdv, restrictAnsPred, bind_map_left]
              change _ = capRes (st' + 1) ((OracleSpec.query (spec := S_W) (.inr wq) : OracleComp S_W _) >>= _)
              dsimp only [capRes]; simp only [OracleComp.construct_query_bind]
              exact bind_congr fun a => ih a.1 st'
  have hId : ∀ (st : ℕ) (Y : OracleComp S_W Bool),
      IsQueryBoundP Y (fun q => q.isRight = true) st → capRes st Y = Y := by
    intro st Y; induction Y using OracleComp.inductionOn generalizing st with
    | pure _ => intro _; rfl
    | query_bind q mx ih =>
        intro hY; obtain ⟨hP, rN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hY
        rcases q with u | wq
        · dsimp only [capRes]; simp only [OracleComp.construct_query_bind]
          exact bind_congr fun r => ih r st (by simpa using rN r)
        · cases st with
          | zero =>
              rcases hP with hF | hLt
              · exact absurd rfl hF
              · omega
          | succ st' =>
              dsimp only [capRes]; simp only [OracleComp.construct_query_bind]
              exact bind_congr fun a => ih a st' (by simpa using rN a)
  unfold eqOnAnsPred; rw [hComm fuel oa]; exact hId fuel _ hQB

/-- Shared Stage-2 wrapper: drops `capInrChal Q_G` and `liftMPrimToHybS0` under `eqOnAnsPred`. -/
theorem eqOnAnsPred_cap_lift_of_raw {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {w ℓ Q_G : ℕ}
    (MP : ModelPrimBundle ℓ Pt)
    {ansPred : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop}
    {raw : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool}
    {tgt : OracleComp (unifSpec + SessGA ℓ) Bool}
    (hRaw : eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) raw) tgt)
    (hSessQB : IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred) tgt)
      (fun q => q.isRight = true) Q_G) :
    eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
        (capInrChal Q_G (liftMPrimToHybS0 w ℓ raw))) tgt := by
  have hCapDrop : eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
        (capInrChal Q_G (liftMPrimToHybS0 w ℓ raw)))
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ)) (liftMPrimToHybS0 w ℓ raw)) := by
    refine eqOnAnsPred_simPrimAdv_capInrChal_of_isQueryBoundP (hybImpl (w := w) MP) ?_
    rw [simPrimAdv_hybImpl_liftMPrimToHybS0]; unfold eqOnAnsPred at hRaw; rw [hRaw]; exact hSessQB
  exact hCapDrop.trans (by rw [simPrimAdv_hybImpl_liftMPrimToHybS0]; exact hRaw)

end FlatAbortLongQueries

/-! ## §3. Honest-Semantics Correspondence (`flatModelStage1Raw`/`2Comp` ↔ `eval1Kernel`/`eval2Kernel`) -/

section ModelHonestSemantics

/-- Honest-`MPrimGA` no-Catch-C-abort contract parameterized by an arbitrary `SessGA` answer
predicate `ansPred` and honest-path snapshot invariants `HPre` / `HPaused` / `HPost`. -/
structure FlatModelNoAbortPred {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ K : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (w n_A : ℕ) (kindOf : G.Domain → Fin K) (counts : Fin K → ℕ)
    (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (flip : Bool) (qFuel₁ qFuel₂ : ℕ) (ansSess : (SessGA ℓ).Domain → ℕ)
    (ansPred : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop)
    (InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (HPre : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (HPaused : G.Domain → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (HPost : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop) : Prop where
  hInitH : ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) []))),
    HPre qFuel₁ counts p.2
  hPreNoAbort : ∀ fuel rem tRem qPRem wPRem snap gq,
    InvPre (fuel + 1) rem tRem qPRem wPRem snap →
    HPre (fuel + 1) rem snap →
    0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n_A →
    ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
          (stepFuel w R.tPre R.tPreK ws.game gq) snap (BitCodec.encode gq)))),
      match p.1 with
      | [] => False
      | true :: _ => HPaused gq (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2
      | false :: _ => HPre fuel (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2
  hResNoAbort : ∀ gq rem tRem qPRem wPRem snap,
    InvPaused gq rem tRem qPRem wPRem snap →
    HPaused gq rem snap →
    ∀ p ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes snap [flip]))),
      p.1 ≠ [] ∧ HPost qFuel₂ rem p.2
  hPostNoAbort : ∀ fuel rem tRem qPRem wPRem snap gq,
    InvPost (fuel + 1) rem tRem qPRem wPRem snap →
    HPost (fuel + 1) rem snap →
    0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n_A →
    ∀ p ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
          (stepFuel w R.tPost R.tPostK ws.game gq) snap (BitCodec.encode gq)))),
      p.1 ≠ [] ∧ HPost fuel (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2

/-- Predicate-guarded support inclusion: whenever `ansPred` implies `ShortAnsAt (SessGA ℓ) ansSess`,
every element in the `restrictAnsPred ansPred` support lies in `supportAnsAt`. -/
theorem mem_supportAnsAt_of_mem_support_simMPrimAdv_pred {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ansSess : (SessGA ℓ).Domain → ℕ}
    {ansPred : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop}
    (hPredShort : ∀ q a, ansPred q a → ShortAnsAt (SessGA ℓ) ansSess q a)
    {α : Type} {X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α} {a : α}
    (ha : a ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X))) :
    a ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) X := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  induction X using OracleComp.inductionOn with
  | pure x =>
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ha
      subst ha; simp [supportAnsAt]
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv, mem_support_bind_iff] at ha
        obtain ⟨v, _, hv⟩ := ha
        unfold supportAnsAt; rw [simulateQ_bind, simulateQ_spec_query]
        exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp [restrictAnsAt], ih v hv⟩
      · rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind] at ha
        obtain ⟨ans, hans, hv⟩ := (mem_support_bind_iff _ _ _).1 ha
        have hShort : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq ans := by
          rcases pq with p | p
          · simp only [simMPrimAdv, ← liftComp_eq_liftM,
              simulateQ_restrictAnsPred_liftComp_unif, support_liftComp] at hans
            exact hMp (.inl p) ans hans
          · simp only [simMPrimAdv, ← liftComp_eq_liftM,
              simulateQ_restrictAnsPred_liftComp_unif, support_liftComp] at hans
            exact hMp (.inr p) ans hans
        unfold supportAnsAt; rw [simulateQ_bind, simulateQ_spec_query]
        refine (mem_support_bind_iff _ _ _).2 ⟨ans, ?_, ih ans hv⟩
        simp only [restrictAnsAt, map_eq_bind_pure_comp]
        exact (mem_support_bind_iff _ _ _).2
          ⟨⟨ans, (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) _ _ pq ans).2 hShort⟩,
            by simp, by simp⟩
      · rw [simulateQ_bind, simulateQ_spec_query] at ha
        change a ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
          (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq)) >>= fun x =>
            simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (mx x))) at ha
        rw [simulateQ_bind, simulateQ_spec_query] at ha
        simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
          mem_support_bind_iff] at ha
        obtain ⟨ans, _, hv⟩ := ha
        unfold supportAnsAt; rw [simulateQ_bind, simulateQ_spec_query]
        refine (mem_support_bind_iff _ _ _).2 ⟨ans.1, ?_, ih ans.1 hv⟩
        simp only [restrictAnsAt, map_eq_bind_pure_comp]
        exact (mem_support_bind_iff _ _ _).2
          ⟨⟨ans.1, (shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) _ _ sq ans.1).2
              (hPredShort sq ans.1 ans.2)⟩, by simp, by simp⟩

/-- Every element in the `support` of `simulateQ (restrictAnsAt ansSess) (simulateQ (simMPrimAdv MP (SessGA ℓ)) X)`
lies in `supportAnsAt (ansBudgetSum (mprimAnsBudget ℓ) ansSess) X`. -/
theorem mem_supportAnsAt_of_mem_support_simMPrimAdv {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ansSess : (SessGA ℓ).Domain → ℕ} {α : Type}
    {X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α} {a : α}
    (ha : a ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X))) :
    a ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) X :=
  mem_supportAnsAt_of_mem_support_simMPrimAdv_pred MP hPtLe hP hSpqr (fun _ _ h => h)
    (by simpa [restrictAnsAt_eq_restrictAnsPred] using ha)

/-- Shared adv/coin Stage-1 lifting identity for `flatLiftStage1ToOut`. -/
private theorem simPrim_hybImpl_flatLiftStage1ToOut_eq {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ιOut ιTgt : Type} {spec_out : OracleSpec ιOut} {spec_tgt : OracleSpec ιTgt}
    (simImpl : QueryImpl (unifSpec + spec_out) (OracleComp spec_tgt))
    (wrap : ∀ {β : Type}, ProbComp β → OracleComp spec_tgt β)
    (hWrapPure : ∀ {β : Type} (b : β), wrap (pure b) = pure b)
    (hWrapBind : ∀ {β₁ β₂ : Type} (u : ProbComp β₁) (k : β₁ → ProbComp β₂),
      wrap (u >>= k) = wrap u >>= fun x => wrap (k x))
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hSimInl : ∀ n, simImpl (.inl n) = wrap (OracleSpec.query (spec := unifSpec) n))
    (hSimLift : ∀ pq, simulateQ simImpl (liftMP pq) =
      wrap ((primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) pq))
    {ansSess : (SessGA ℓ).Domain → ℕ} {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hZero : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) flatSessPred 0) :
    simulateQ simImpl (flatLiftStage1ToOut liftMP dflt X) =
      wrap (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  have hLiftProb : ∀ {β : Type} (u : ProbComp β)
      (k₁ : β → OracleComp spec_tgt α) (k₂ : β → OracleComp (unifSpec + SessGA ℓ) α),
      (∀ b ∈ support u, k₁ b = wrap (stageOneAsProbComp (k₂ b))) →
      (wrap u >>= k₁) = wrap (stageOneAsProbComp ((liftM u : OracleComp (unifSpec + SessGA ℓ) β) >>= k₂)) := by
    intro β u k₁ k₂ hk
    rw [← liftComp_eq_liftM (mx := u)]
    induction u using OracleComp.inductionOn with
    | pure b => rw [hWrapPure, pure_bind, liftComp_pure, pure_bind]; exact hk b (by simp)
    | query_bind n mu ihu =>
        have hStep : stageOneAsProbComp
            (liftComp ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= mu)
                (unifSpec + SessGA ℓ) >>= k₂) =
            ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun r =>
              stageOneAsProbComp (liftComp (mu r) (unifSpec + SessGA ℓ) >>= k₂)) := by
          rw [liftComp_bind, bind_assoc]; unfold stageOneAsProbComp
          simp only [simulateQ_bind, liftComp_query]; rfl
        change (wrap ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= mu) >>= k₁) =
          wrap (stageOneAsProbComp
            (liftComp ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= mu)
              (unifSpec + SessGA ℓ) >>= k₂))
        rw [hStep, hWrapBind, hWrapBind, bind_assoc]
        exact bind_congr fun r => ihu r fun b hb =>
          hk b ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, hb⟩)
  induction X using OracleComp.inductionOn with
  | pure a => simp only [flatLiftStage1ToOut, OracleComp.construct_pure, simulateQ_pure, stageOneAsProbComp, hWrapPure]
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · rw [simulateQ_bind, simulateQ_spec_query] at hZero
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (.inl u)) >>= _) flatSessPred 0 at hZero
        rw [isQueryBoundP_query_bind_iff] at hZero
        change simulateQ simImpl (liftM (OracleSpec.query (spec := unifSpec + spec_out) (.inl u)) >>=
          fun v => flatLiftStage1ToOut liftMP dflt (mx v)) = _
        unfold stageOneAsProbComp
        simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv, hSimInl]
        change (wrap (OracleSpec.query (spec := unifSpec) u) >>= _) =
          wrap ((OracleSpec.query (spec := unifSpec) u : ProbComp _) >>= _)
        rw [hWrapBind]; exact bind_congr fun v => ih v (by simpa using hZero.2 v)
      · rw [simulateQ_bind, simulateQ_spec_query] at hZero
        simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hZero
        rw [isQueryBoundP_qbind_flat] at hZero
        change simulateQ simImpl (liftMP pq >>= fun a => flatLiftStage1ToOut liftMP dflt (mx a)) = _
        rw [simulateQ_bind, hSimLift pq, simulateQ_bind, simulateQ_spec_query]
        rcases pq with p | p
        · exact hLiftProb (primImpl MP.P p) _ _ fun a ha =>
            ih a (by simpa using hZero.2 ⟨a, (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) _ _ (.inl p) a).2 (hMp (.inl p) a ha)⟩)
        · exact hLiftProb
            (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p) _ _ fun a ha =>
            ih a (by simpa using hZero.2 ⟨a, (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) _ _ (.inr p) a).2 (hMp (.inr p) a ha)⟩)
      · rw [simulateQ_bind, simulateQ_spec_query] at hZero
        simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hZero
        rw [isQueryBoundP_qbind_flat] at hZero
        rcases hZero.1 with hF | hLt
        · simp at hF
        · omega

/-- Simulating `flatLiftStage1ToOut (hybLiftMP_adv w ℓ W_leaf)` under `simPrimAdv (hybImpl MP) W_leaf`
equals `liftM (stageOneAsProbComp (simulateQ (simMPrimAdv MP (SessGA ℓ)) X))` whenever `X` makes `0`
`SessGA` queries. -/
theorem simPrimAdv_hybImpl_flatLiftStage1ToOut_adv_eq_liftM {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {w ℓ : ℕ}
    (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    {ansSess : (SessGA ℓ).Domain → ℕ} {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hZero : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) flatSessPred 0) :
    simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf)
      (flatLiftStage1ToOut (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) dflt X) =
    (liftM (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) :
      OracleComp (unifSpec + W_leaf) α) :=
  simPrim_hybImpl_flatLiftStage1ToOut_eq MP hPtLe hP hSpqr
    (simPrimAdv (hybImpl (w := w) MP) W_leaf) (fun u => liftM u)
    (fun b => by simp) (fun u k => by simp only [← liftComp_eq_liftM, liftComp_bind])
    (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf)
    (fun n => by dsimp only [simPrimAdv]; rfl)
    (fun pq => by
      change simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf)
        (liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl (.inl ⟨pq⟩))))) = _
      rw [simulateQ_spec_query]
      rcases pq with p | p <;> rfl)
    dflt X hZero

/-- Coin-mode twin of `simPrimAdv_hybImpl_flatLiftStage1ToOut_adv_eq_liftM`. -/
theorem simPrimCoin_hybImpl_flatLiftStage1ToOut_coin_eq {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {w ℓ : ℕ}
    (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ansSess : (SessGA ℓ).Domain → ℕ} {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hZero : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) flatSessPred 0) :
    simulateQ (simPrimCoin (hybImpl (w := w) MP))
      (flatLiftStage1ToOut (hybLiftMP_coin (Pt := Pt) w ℓ) dflt X) =
    stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X) :=
  simPrim_hybImpl_flatLiftStage1ToOut_eq MP hPtLe hP hSpqr
    (simPrimCoin (hybImpl (w := w) MP)) id (fun _ => rfl) (fun _ _ => rfl)
    (hybLiftMP_coin (Pt := Pt) w ℓ) (fun _ => rfl)
    (fun pq => by
      change simulateQ (simPrimCoin (hybImpl (w := w) MP))
        (liftM (OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inr (.inl ⟨pq⟩)))) = _
      rw [simulateQ_spec_query]
      rcases pq with p | p <;> rfl)
    dflt X hZero

/-- Helper: `advContOfCfg` at `ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0` equals `evalOracleRAM`. -/
theorem advContOfCfg_eq_evalOracleRAM {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A : ℕ} (p_A : RAMProgram r_A) (dOut : Bool) {c_A0 : RAMCfg r_A}
    (hLA : ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0) :
    advContOfCfg (G := G) w T_A p_A dOut T_A c_A0 =
      evalOracleRAM (spec := G) w RAMMacros.none p_A dOut T_A () := by
  unfold advContOfCfg evalOracleRAM ramRunPhase
  have hEnc : BitCodec.encode () = ([] : List Bool) := rfl
  rw [hEnc, hLA]
  exact bind_congr fun res => by
    cases res with
    | none => rfl
    | some p =>
        rcases p with ⟨out, _⟩; dsimp only [decodeOrDefault]
        cases BitCodec.decode (α := Bool) out <;> rfl

private theorem flatModelStage1Loop_nonquery {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A w T_A fuelA qFuel : ℕ}
    {p_A : RAMProgram r_A} {R : TwoStageRAMTransducer}
    {tPreFn : G.Domain → ℕ} {decR : (q : G.Domain) → List Bool → G.Range q}
    {dfltCtx : PrefixCtx} {c_A : RAMCfg r_A} {snap : RAMSnapshot R.r} {instr : RAMInstr r_A}
    (hp : p_A[c_A.pc]? = some instr)
    (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatModelStage1Loop (Pt := Pt) (ℓ := ℓ) w T_A p_A R tPreFn decR dfltCtx (fuelA + 1) c_A qFuel snap =
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A >>= fun st =>
        match st with
        | .next c_A' => flatModelStage1Loop (Pt := Pt) (ℓ := ℓ) w T_A p_A R tPreFn decR dfltCtx fuelA c_A' qFuel snap
        | .halt outBits _ =>
            let b := decodeOrDefault false outBits
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD snap [b] >>=
              fun (chBits, snap') => pure (decodeOrDefault dfltCtx chBits, FlatModelMid.done b snap')
        | .fault => pure (flatModelDfltCtx G r_A R.r dfltCtx)) := by
  conv_lhs => unfold flatModelStage1Loop
  rw [hp]; cases instr <;> first | exact absurd rfl (hNQ _ _ _ _) | rfl

private theorem flatModelStage2Loop_nonquery {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A w T_A fuelA qFuel : ℕ}
    {p_A : RAMProgram r_A} {R : TwoStageRAMTransducer}
    {tPostFn : G.Domain → ℕ} {decR : (q : G.Domain) → List Bool → G.Range q}
    {flip : Bool} {c_A : RAMCfg r_A} {snap : RAMSnapshot R.r} {instr : RAMInstr r_A}
    (hp : p_A[c_A.pc]? = some instr)
    (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatModelStage2Loop (Pt := Pt) (ℓ := ℓ) w T_A p_A R tPostFn decR flip (fuelA + 1) c_A qFuel snap =
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A >>= fun st =>
        match st with
        | .next c_A' => flatModelStage2Loop (Pt := Pt) (ℓ := ℓ) w T_A p_A R tPostFn decR flip fuelA c_A' qFuel snap
        | .halt outBits _ =>
            let b := decodeOrDefault false outBits
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap [b, flip] >>=
              fun (outF, _) => pure (decodeOrDefault false outF)
        | .fault =>
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap [false, flip] >>=
              fun (outF, _) => pure (decodeOrDefault false outF)) := by
  conv_lhs => unfold flatModelStage2Loop
  rw [hp]; cases instr <;> first | exact absurd rfl (hNQ _ _ _ _) | rfl

section WithHonestSpec

variable {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  {ℓ r_A K w slotWords T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot
    nChMax n_sess nAns_sess : ℕ}
  {ans_A : G.Domain → ℕ}
  {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
  {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
  {kindOf : G.Domain → Fin K} {counts : Fin K → ℕ}
  {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256}
  {ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
    Unit PrefixCtx Bool Unit Bool Bool}
  {dfltCtx : PrefixCtx} {flip : Bool}
  {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {HPre : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop}
  {HPaused : G.Domain → (Fin K → ℕ) → RAMSnapshot R.r → Prop}
  (MP : ModelPrimBundle ℓ Pt)
  (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
  (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
    qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
    InvPre InvPaused InvDone InvPost InvFin)

include MP hPtLe hP hSpqr S

section Stage1Pre

variable
  (hInitH : ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) []))), HPre qFuel₁ counts p.2)
  (hPreNoAb : ∀ fuel rem tRem qPRem wPRem snap gq,
    InvPre (fuel + 1) rem tRem qPRem wPRem snap → HPre (fuel + 1) rem snap →
    0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n_A →
    ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
          (stepFuel w R.tPre R.tPreK ws.game gq) snap (BitCodec.encode gq)))),
      match p.1 with
      | [] => False
      | true :: _ => HPaused gq (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2
      | false :: _ => HPre fuel (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2)

include hInitH hPreNoAb

private theorem flatModel_honest_stage1_eq_pre :
    eqOnAnsAt (spec := SessGA ℓ) ansSess
      (Prod.map id (FlatModelMid.toRAMMid (G := G) w T_A p_A dOut) <$>
        simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (flatModelStage1Raw w T_A qFuel₁ p_A R ws dfltCtx))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (R.eval1Kernel w RAMMacros.none ws
          (fun _ => evalOracleRAM (spec := G) w RAMMacros.none p_A dOut T_A ()) () qFuel₁)) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hLoop : ∀ fuelA qFuel rem tRem qPRem wPRem (c_A : RAMCfg r_A) (snap : RAMSnapshot R.r),
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < 2 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A →
      InvPre qFuel rem tRem qPRem wPRem snap → HPre qFuel rem snap →
      eqOnAnsAt (spec := SessGA ℓ) ansSess
        (Prod.map id (FlatModelMid.toRAMMid (G := G) w T_A p_A dOut) <$>
          simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (flatModelStage1Loop w T_A p_A R (stepFuel w R.tPre R.tPreK ws.game) ws.game.decR dfltCtx
              fuelA c_A qFuel snap))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD
            ws.game ws.cCh ws.cAOut (advContOfCfg (G := G) w T_A p_A dOut fuelA c_A) qFuel snap)) := by
    intro fuelA; induction fuelA with
    | zero => intro _ _ _ _ _ _ _ hH _ _ _ _; exact False.elim hH
    | succ fuelA ih =>
        intro qFuel rem tRem qPRem wPRem c_A snap hH hC hK hI hHPre
        obtain ⟨instr, hp⟩ := pc_isSome_of_noFault G (hH.2.2.2.2.2 .fault)
        by_cases hQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
        · rcases hQ with ⟨ptr, len, outR, outLen, rfl⟩
          unfold flatModelStage1Loop; rw [hp]; dsimp only
          obtain ⟨hPre, hFit, gq, hDec, hGQLen, hRemPos, hAdvNext⟩ :=
            adv_paused_ok_of_query hw0 S.hLawG hp hH hC hK
          simp only [hPre, hFit, hDec, ↓reduceIte]
          rw [advContOfCfg_at_query hp hPre hFit hDec]
          cases qFuel with
          | zero =>
              unfold eqOnAnsAt
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, S.hWire.hAOutDef,
                S.hWire.hAOutEnc, S.hWire.hChDec, map_eq_bind_pure_comp, simulateQ_bind,
                simulateQ_pure, bind_assoc, pure_bind]; rfl
          | succ qFuel' =>
              unfold eqOnAnsAt
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, S.hWire.hGameEnc,
                S.hWire.hChDec, map_eq_bind_pure_comp, simulateQ_bind, bind_assoc]
              refine oracleComp_bind_congr_support _ _ _ fun ⟨outBits, snap'⟩ hres => ?_
              have hHStep := hPreNoAb qFuel' rem tRem qPRem wPRem snap gq hI hHPre hRemPos hGQLen _ hres
              have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
              obtain ⟨_, _, _, _, hP⟩ := support_evalRAMPhase_of_haltsFlat
                (S.hPre qFuel' rem tRem qPRem wPRem snap gq hI hRemPos hGQLen).1 (outBits, snap') hInS
              cases outBits with
              | nil => exact False.elim hHStep
              | cons b0 tl =>
                  cases b0 with
                  | true =>
                      simp only [simulateQ_pure, pure_bind, Function.comp_apply,
                        Prod.map_apply, id_eq, FlatModelMid.toRAMMid]
                  | false =>
                      obtain ⟨hRLen, hPairEnc, hInvNext⟩ := hP.2.2.2.2
                      have hShortA := shortAnsAt_of_pair_encode_append (ansG := ans_A) hRLen hPairEnc
                      obtain ⟨hF1, hF2, hT1, _, hHNext, hCNext, hKNext⟩ := hAdvNext _ hShortA
                      dsimp only [advQueryCont]; simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
                      have hIH := ih qFuel' _ _ _ _ _ snap' hHNext hCNext hKNext hInvNext hHStep
                      unfold eqOnAnsAt at hIH
                      simpa only [map_eq_bind_pure_comp, simulateQ_bind, bind_assoc,
                        runRAMStage1Loop, S.hWire.hGameEnc, S.hWire.hChDec] using hIH
        · have hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
            fun ptr len outR outLen h => hQ ⟨ptr, len, outR, outLen, h⟩
          have hNoQ : ∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen) :=
            fun ptr len outR outLen h => by rw [hp] at h; cases h; exact hNQ _ _ _ _ rfl
          rw [flatModelStage1Loop_nonquery hp hNQ, advContOfCfg_at_nonquery]
          exact ramStepWithin_nonquery_bind_congr G (MPrimGA ℓ Pt + SessGA ℓ)
            (ans₁ := ans_A)
            (fun X => simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
              (Prod.map id (FlatModelMid.toRAMMid (G := G) w T_A p_A dOut) <$>
                simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X))
            (fun Y => simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
              (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
                (runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD
                  ws.game ws.cCh ws.cAOut Y qFuel snap)))
            _ _ hp hNQ (hH.2.2.2.2.2 .fault)
            (fun n k₂ k₁ hk => by
              rw [runRAMStage1Loop_rand]
              simp only [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_spec_query,
                simMPrimAdv, bind_assoc]
              exact bind_congr fun v => by
                simpa only [map_eq_bind_pure_comp, simulateQ_bind, bind_assoc] using hk v)
            (fun c_A' hInG => ih qFuel rem tRem qPRem wPRem c_A' snap
              (hH.2.2.2.2.2 (.next c_A') hInG) (hC.2 (.next c_A') hInG)
              (ramKindBudgetAt_step_nonquery hK hNoQ hInG) hI hHPre)
            (fun outBits _ hInG => by
              obtain ⟨y, _, hDecY⟩ := (hH.2.2.2.2.2 (.halt outBits _) hInG).2.2.2.2
              have hDecEq : decodeOrDefault false outBits = y := by unfold decodeOrDefault; rw [hDecY]
              dsimp only; rw [hDecY, hDecEq]
              simp only [runRAMStage1Loop, OracleComp.construct_pure, S.hWire.hAOutEnc,
                S.hWire.hChDec, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure,
                bind_assoc, pure_bind]; rfl)
  unfold flatModelStage1Raw MainSecurity.TwoStageRAMTransducer.eval1Kernel eqOnAnsAt
  simp only [S.hWire.hIn1Enc, map_eq_bind_pure_comp, simulateQ_bind, bind_assoc]
  refine oracleComp_bind_congr_support _ _ _ fun ⟨_, snap₀⟩ hres => ?_
  have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
  obtain ⟨_, _, _, _, hP0⟩ := support_evalRAMPhase_of_haltsFlat S.hInit.1 (_, snap₀) hInS
  obtain ⟨c_A0, hLA, hHA0⟩ := S.hAdvHalts
  rw [hLA, ← advContOfCfg_eq_evalOracleRAM p_A dOut hLA]
  have hIH := hLoop T_A qFuel₁ counts _ _ _ c_A0 snap₀ hHA0 (S.hAdvCanon c_A0 hLA) (S.hAdvKind c_A0 hLA)
    hP0.2.2.2.2 (hInitH (_, snap₀) hres)
  unfold eqOnAnsAt at hIH
  simpa only [map_eq_bind_pure_comp, simulateQ_bind, bind_assoc] using hIH

/-- Stage-1 `stageOneAsProbComp` corollary of `flatModel_honest_stage1_eq_pre`. -/
theorem flatModel_honest_stage1_probComp_eq_pre :
    Prod.map id (FlatModelMid.toRAMMid (G := G) w T_A p_A dOut) <$>
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (flatModelStage1Raw w T_A qFuel₁ p_A R ws dfltCtx)) =
    stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (R.eval1Kernel w RAMMacros.none ws
        (fun _ => evalOracleRAM (spec := G) w RAMMacros.none p_A dOut T_A ()) () qFuel₁)) :=
  stageOneAsProbComp_map_eq_of_eqOnAnsAt MP hPtLe hP hSpqr
    (dfltCtx, .done false (RAMSnapshot.empty R.r)) _ _ _
    (flatModelStage1Raw_zero_inr S)
    (flatModel_honest_stage1_eq_pre MP hPtLe hP hSpqr S hInitH hPreNoAb)

/-- Every context `o` in the honest Stage-1 support satisfies the Stage-2 invariant (`InvDone` or
`InvPaused ∧ HPaused ∧ FlatModelPausedAdvOK`) and is never `.aborted`. -/
theorem flatModel_honest_stage1_support_inv_pre :
    ∀ o ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (flatModelStage1Raw w T_A qFuel₁ p_A R ws dfltCtx))),
      match o.2 with
      | .done _ snap₂ => ∃ tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧ InvDone tRem qPRem wPRem snap₂
      | .paused gq snap₂ c_A fuelA ptr len outR outLen _ =>
          ∃ rem tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧ InvPaused gq rem tRem qPRem wPRem snap₂ ∧
            HPaused gq rem snap₂ ∧
            FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rem
      | .aborted => False := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hCD : ∀ fuel rem tRem qPRem wPRem snap b, qPRem ≤ Q_P_tot → InvPre fuel rem tRem qPRem wPRem snap →
      ∀ o ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD snap [b] >>=
            fun p => pure (decodeOrDefault dfltCtx p.1, (FlatModelMid.done b p.2 : FlatModelMid G r_A R.r))))),
        match o.2 with
        | .done _ snap₂ => ∃ tR qP wP, qP ≤ Q_P_tot ∧ InvDone tR qP wP snap₂
        | _ => False := fun fuel rem tRem qPRem wPRem snap b hqLe hI o ho => by
    rw [simulateQ_bind, simulateQ_bind] at ho
    obtain ⟨res, hres, ho'⟩ := (mem_support_bind_iff _ _ _).1 ho
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'; subst ho'
    have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
    obtain ⟨tU, qP, _, wP, hP⟩ := support_evalRAMPhase_of_haltsFlat
      (S.hCD fuel rem tRem qPRem wPRem snap b hI).1 res hInS
    exact ⟨tRem - tU, qPRem - qP, wPRem - wP, by omega, hP.2.2.2.2.2⟩
  have hLoop : ∀ fuelA qFuel rem tRem qPRem wPRem (c_A : RAMCfg r_A) (snap : RAMSnapshot R.r),
      qPRem ≤ Q_P_tot →
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < 2 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A →
      InvPre qFuel rem tRem qPRem wPRem snap → HPre qFuel rem snap →
      ∀ o ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (flatModelStage1Loop w T_A p_A R (stepFuel w R.tPre R.tPreK ws.game) ws.game.decR dfltCtx
            fuelA c_A qFuel snap))),
        match o.2 with
        | .done _ snap₂ => ∃ tR qP wP, qP ≤ Q_P_tot ∧ InvDone tR qP wP snap₂
        | .paused gq snap₂ c_A fuelA ptr len outR outLen _ =>
            ∃ rm tR qP wP, qP ≤ Q_P_tot ∧ InvPaused gq rm tR qP wP snap₂ ∧
              HPaused gq rm snap₂ ∧
              FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rm
        | .aborted => False := by
    intro fuelA; induction fuelA with
    | zero => intro _ _ _ _ _ _ _ _ hH _ _ _ _ _ _; exact False.elim hH
    | succ fuelA ih =>
        intro qFuel rem tRem qPRem wPRem c_A snap hqLe hH hC hK hI hHPre o ho
        obtain ⟨instr, hp⟩ := pc_isSome_of_noFault G (hH.2.2.2.2.2 .fault)
        by_cases hQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
        · rcases hQ with ⟨ptr, len, outR, outLen, rfl⟩
          unfold flatModelStage1Loop at ho; rw [hp] at ho; dsimp only at ho
          obtain ⟨hPre, hFit, gq, hDec, hGQLen, hRemPos, hAdvNext⟩ :=
            adv_paused_ok_of_query hw0 S.hLawG hp hH hC hK
          simp only [hPre, hFit, hDec, ↓reduceIte] at ho
          cases qFuel with
          | zero =>
              have hR := hCD 0 rem tRem qPRem wPRem snap false hqLe hI o ho
              cases hO2 : o.2 <;> simp [hO2] at hR ⊢; exact hR
          | succ qFuel' =>
              rw [simulateQ_bind, simulateQ_bind] at ho
              obtain ⟨⟨outBits, snap'⟩, hres, ho'⟩ := (mem_support_bind_iff _ _ _).1 ho
              have hHStep := hPreNoAb qFuel' rem tRem qPRem wPRem snap gq hI hHPre hRemPos hGQLen _ hres
              have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
              obtain ⟨tU, qP, _, wP, hP⟩ := support_evalRAMPhase_of_haltsFlat
                (S.hPre qFuel' rem tRem qPRem wPRem snap gq hI hRemPos hGQLen).1 (outBits, snap') hInS
              cases outBits with
              | nil => exact False.elim hHStep
              | cons b0 tl =>
                  cases b0 with
                  | true =>
                      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'; subst ho'
                      exact ⟨_, tRem - tU, qPRem - qP, wPRem - wP, by omega, hP.2.2.2.2.2.2, hHStep, hAdvNext⟩
                  | false =>
                      obtain ⟨hRLen, hPairEnc, hInvNext⟩ := hP.2.2.2.2
                      have hShortA := shortAnsAt_of_pair_encode_append (ansG := ans_A) hRLen hPairEnc
                      obtain ⟨hF1, hF2, hT1, _, hHNext, hCNext, hKNext⟩ := hAdvNext _ hShortA
                      dsimp only at ho'; simp only [hF1, hF2, and_self, hT1, ↓reduceIte] at ho'
                      exact ih qFuel' _ _ _ _ _ snap' (by omega) hHNext hCNext hKNext hInvNext hHStep o ho'
        · have hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
            fun ptr len outR outLen h => hQ ⟨ptr, len, outR, outLen, h⟩
          rw [flatModelStage1Loop_nonquery hp hNQ, simulateQ_bind, simulateQ_bind] at ho
          obtain ⟨st, hst, ho'⟩ := (mem_support_bind_iff _ _ _).1 ho
          have hNoQ : ∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen) :=
            fun ptr len outR outLen h => by rw [hp] at h; cases h; exact hNQ _ _ _ _ rfl
          have hInG : st ∈ supportAnsAt (spec := G) ans_A
              (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) := by
            rw [← supportAnsAt_ramStepWithin_nonquery_eq (MPrimGA ℓ Pt + SessGA ℓ) G _ _ hNoQ]
            exact mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hst
          have hHN := hH.2.2.2.2.2 st hInG
          cases st with
          | fault => exact False.elim hHN
          | halt _ _ =>
              have hR := hCD _ _ _ _ _ snap _ hqLe hI o ho'
              cases hO2 : o.2 <;> simp [hO2] at hR ⊢; exact hR
          | next c_A' =>
              exact ih qFuel rem tRem qPRem wPRem c_A' snap hqLe hHN (hC.2 (.next c_A') hInG)
                (ramKindBudgetAt_step_nonquery hK hNoQ hInG) hI hHPre o ho'
  intro o ho; unfold flatModelStage1Raw at ho; rw [simulateQ_bind, simulateQ_bind] at ho
  obtain ⟨⟨_, snap₀⟩, hres, ho'⟩ := (mem_support_bind_iff _ _ _).1 ho
  have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
  obtain ⟨tU, qP, _, wP, hP0⟩ := support_evalRAMPhase_of_haltsFlat S.hInit.1 (_, snap₀) hInS
  obtain ⟨c_A0, hLA, hHA0⟩ := S.hAdvHalts; rw [hLA] at ho'
  exact hLoop T_A qFuel₁ counts (T_R_tot - tU) (Q_P_tot - qP) (W_P_tot - wP) c_A0 snap₀ (by omega)
    hHA0 (S.hAdvCanon c_A0 hLA) (S.hAdvKind c_A0 hLA) hP0.2.2.2.2 (hInitH (_, snap₀) hres) o ho'

end Stage1Pre

private theorem flatModel_honest_stage2_raw_eq_pred
    {HPost : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop}
    (ansPred : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop)
    (hPredShort : ∀ q a, ansPred q a → ShortAnsAt (SessGA ℓ) ansSess q a)
    (hNoAb : FlatModelNoAbortPred MP w n_A kindOf counts R ws flip qFuel₁ qFuel₂ ansSess ansPred
      InvPre InvPaused InvPost HPre HPaused HPost)
    (o : FlatModelCtx G r_A R.r)
    (hValid : match o.2 with
      | .done _ snap₂ => ∃ tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧ InvDone tRem qPRem wPRem snap₂
      | .paused gq snap₂ c_A fuelA ptr len outR outLen _ =>
          ∃ rem tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧ InvPaused gq rem tRem qPRem wPRem snap₂ ∧
            HPaused gq rem snap₂ ∧
            FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rem
      | .aborted => False) :
    eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
          InvPaused InvDone o))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (R.eval2Kernel w RAMMacros.none ws
          (o.2.toRAMMid (G := G) w T_A p_A dOut) flip qFuel₂)) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hLoop : ∀ fuelA qFuel rem tRem qPRem wPRem (c_A : RAMCfg r_A) (snap : RAMSnapshot R.r),
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < 2 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A →
      InvPost qFuel rem tRem qPRem wPRem snap → HPost qFuel rem snap →
      eqOnAnsPred (spec := SessGA ℓ) ansPred
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (flatModelStage2Loop w T_A p_A R (stepFuel w R.tPost R.tPostK ws.game) ws.game.decR flip
            fuelA c_A qFuel snap))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (do
            let (b, snap₂) ← runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
              (advContOfCfg (G := G) w T_A p_A dOut fuelA c_A) qFuel snap
            let (outBits, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R.finishP R.tFin snap₂ (ws.cAOut.encode b ++ ws.cIn₂.encode flip)
            pure (ws.cOut.decodeOut outBits))) := by
    intro fuelA; induction fuelA with
    | zero => intro _ _ _ _ _ _ _ hH _ _ _ _; exact False.elim hH
    | succ fuelA ih =>
        intro qFuel rem tRem qPRem wPRem c_A snap hH hC hK hI hHPost
        obtain ⟨instr, hp⟩ := pc_isSome_of_noFault G (hH.2.2.2.2.2 .fault)
        by_cases hQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
        · rcases hQ with ⟨ptr, len, outR, outLen, rfl⟩
          unfold flatModelStage2Loop; rw [hp]; dsimp only
          obtain ⟨hPre, hFit, gq, hDec, hGQLen, hRemPos, hAdvNext⟩ :=
            adv_paused_ok_of_query hw0 S.hLawG hp hH hC hK
          simp only [hPre, hFit, hDec, ↓reduceIte]
          rw [advContOfCfg_at_query hp hPre hFit hDec]
          cases qFuel with
          | zero =>
              unfold eqOnAnsPred
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, pure_bind,
                S.hWire.hAOutDef, S.hWire.hAOutEnc, S.hWire.hIn2Enc, S.hWire.hOutDec,
                List.cons_append, List.nil_append]
          | succ qFuel' =>
              unfold eqOnAnsPred
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, S.hWire.hGameEnc,
                simulateQ_bind, bind_assoc]
              refine oracleComp_bind_congr_support _ _ _ fun ⟨respBits, snap'⟩ hres => ?_
              obtain ⟨hNE, hHPostNext⟩ := hNoAb.hPostNoAbort qFuel' rem tRem qPRem wPRem snap gq hI hHPost hRemPos hGQLen _ hres
              have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv_pred MP hPtLe hP hSpqr hPredShort hres
              obtain ⟨_, _, _, _, hP⟩ := support_evalRAMPhase_of_haltsFlat
                (S.hPost qFuel' rem tRem qPRem wPRem snap gq hI hRemPos hGQLen).1 (respBits, snap') hInS
              cases respBits with
              | nil => exact absurd rfl hNE
              | cons b0 tl =>
                  rcases hP.2.2.2 with hNil | ⟨hRLen, hPairEnc, hInvNext⟩
                  · cases hNil
                  · have hShortA := shortAnsAt_of_pair_encode_append (ansG := ans_A) hRLen hPairEnc
                    obtain ⟨hF1, hF2, hT1, _, hHNext, hCNext, hKNext⟩ := hAdvNext _ hShortA
                    dsimp only [advQueryCont]; simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
                    have hIH := ih qFuel' _ _ _ _ _ snap' hHNext hCNext hKNext hInvNext hHPostNext
                    unfold eqOnAnsPred at hIH
                    simpa only [simulateQ_bind, simulateQ_pure, bind_assoc,
                      runRAMHandleLoop, S.hWire.hGameEnc] using hIH
        · have hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
            fun ptr len outR outLen h => hQ ⟨ptr, len, outR, outLen, h⟩
          have hNoQ : ∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen) :=
            fun ptr len outR outLen h => by rw [hp] at h; cases h; exact hNQ _ _ _ _ rfl
          rw [flatModelStage2Loop_nonquery hp hNQ, advContOfCfg_at_nonquery]
          exact ramStepWithin_nonquery_bind_congr G (MPrimGA ℓ Pt + SessGA ℓ)
            (ans₁ := ans_A)
            (fun X => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
              (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X))
            (fun Y => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
              (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) do
                let (b, snap₂) ← runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut Y qFuel snap
                let (outBits, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  R.finishP R.tFin snap₂ (ws.cAOut.encode b ++ ws.cIn₂.encode flip)
                pure (ws.cOut.decodeOut outBits)))
            _ _ hp hNQ (hH.2.2.2.2.2 .fault)
            (fun n k₂ k₁ hk => by
              rw [runRAMHandleLoop_rand, bind_assoc]
              simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv]
              exact bind_congr fun v => by simpa only [simulateQ_bind, simulateQ_pure, bind_assoc] using hk v)
            (fun c_A' hInG => ih qFuel rem tRem qPRem wPRem c_A' snap
              (hH.2.2.2.2.2 (.next c_A') hInG) (hC.2 (.next c_A') hInG)
              (ramKindBudgetAt_step_nonquery hK hNoQ hInG) hI hHPost)
            (fun outBits _ hInG => by
              obtain ⟨y, _, hDecY⟩ := (hH.2.2.2.2.2 (.halt outBits _) hInG).2.2.2.2
              have hDecEq : decodeOrDefault false outBits = y := by unfold decodeOrDefault; rw [hDecY]
              dsimp only; rw [hDecY, hDecEq]
              simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind,
                S.hWire.hAOutEnc, S.hWire.hIn2Enc, S.hWire.hOutDec,
                List.cons_append, List.nil_append])
  rcases o with ⟨ctx, mid⟩
  cases mid with
  | aborted => exact False.elim hValid
  | done b snap₂ =>
      dsimp only at hValid
      unfold flatModelStage2Raw MainSecurity.TwoStageRAMTransducer.eval2Kernel
      dsimp only [FlatModelMid.toRAMMid]
      simp only [hValid, ↓reduceIte, S.hWire.hAOutEnc, S.hWire.hIn2Enc, S.hWire.hOutDec,
        List.cons_append, List.nil_append]; rfl
  | paused gq snap₂ c_A fuelA ptr len outR outLen k =>
      obtain ⟨rem, tRem, qPRem, wPRem, hqLe, hInvP, hHPaused, hAdvOK⟩ := hValid
      have hEx : ∃ rm tR qP wP, qP ≤ Q_P_tot ∧ InvPaused gq rm tR qP wP snap₂ ∧
          FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rm :=
        ⟨rem, tRem, qPRem, wPRem, hqLe, hInvP, hAdvOK⟩
      unfold flatModelStage2Raw MainSecurity.TwoStageRAMTransducer.eval2Kernel
      dsimp only [FlatModelMid.toRAMMid]
      simp only [hEx, ↓reduceIte, S.hWire.hIn2Enc]
      unfold eqOnAnsPred; simp only [simulateQ_bind]
      refine oracleComp_bind_congr_support _ _ _ fun ⟨respBits, snap'⟩ hres => ?_
      obtain ⟨hNE, hHPost0⟩ := hNoAb.hResNoAbort gq rem tRem qPRem wPRem snap₂ hInvP hHPaused _ hres
      have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv_pred MP hPtLe hP hSpqr hPredShort hres
      obtain ⟨_, _, _, _, hP⟩ := support_evalRAMPhase_of_haltsFlat
        (S.hRes gq rem tRem qPRem wPRem snap₂ hInvP).1 (respBits, snap') hInS
      cases respBits with
      | nil => exact absurd rfl hNE
      | cons b0 tl =>
          rcases hP.2.2.2 with hNil | ⟨hRLen, hPairEnc, hInvPost⟩
          · cases hNil
          · have hShortA := shortAnsAt_of_pair_encode_append (ansG := ans_A) hRLen hPairEnc
            obtain ⟨hF1, hF2, hT1, _, hHNext, hCNext, hKNext⟩ := hAdvOK _ hShortA
            dsimp only [advQueryCont]; simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
            have hL := hLoop fuelA qFuel₂ rem _ _ _ _ snap' hHNext hCNext hKNext hInvPost hHPost0
            unfold eqOnAnsPred at hL
            simpa only [simulateQ_bind, bind_assoc, S.hWire.hIn2Enc] using hL

/-- Predicate-guarded Stage-2 honest-semantics correspondence including `capInrChal Q_G_tot` and
`liftMPrimToHybS0`: matches `simulateQ (simPrimAdv (hybImpl MP) (SessGA ℓ)) (flatModelStage2Comp o)`
to `simulateQ (simMPrimAdv MP (SessGA ℓ)) (R.eval2Kernel ...)` under `eqOnAnsPred ansPred`. -/
theorem flatModel_honest_stage2_comp_eq_pred
    {HPost : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop}
    (ansPred : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop)
    (hPredShort : ∀ q a, ansPred q a → ShortAnsAt (SessGA ℓ) ansSess q a)
    (hNoAb : FlatModelNoAbortPred MP w n_A kindOf counts R ws flip qFuel₁ qFuel₂ ansSess ansPred
      InvPre InvPaused InvPost HPre HPaused HPost)
    (o : FlatModelCtx G r_A R.r)
    (hValid : match o.2 with
      | .done _ snap₂ => ∃ tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧ InvDone tRem qPRem wPRem snap₂
      | .paused gq snap₂ c_A fuelA ptr len outR outLen _ =>
          ∃ rem tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧ InvPaused gq rem tRem qPRem wPRem snap₂ ∧
            HPaused gq rem snap₂ ∧
            FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rem
      | .aborted => False)
    (hSessQB : IsQueryBoundP
      (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (R.eval2Kernel w RAMMacros.none ws
            (o.2.toRAMMid (G := G) w T_A p_A dOut) flip qFuel₂)))
      (fun q => q.isRight = true) Q_G_tot) :
    eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
        (flatModelStage2Comp w T_A Q_A Sp_A Q_P_tot Q_G_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
          InvPaused InvDone o))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (R.eval2Kernel w RAMMacros.none ws
          (o.2.toRAMMid (G := G) w T_A p_A dOut) flip qFuel₂)) :=
  eqOnAnsPred_cap_lift_of_raw MP
    (flatModel_honest_stage2_raw_eq_pred MP hPtLe hP hSpqr S ansPred hPredShort hNoAb o hValid) hSessQB

end WithHonestSpec
end ModelHonestSemantics

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem
