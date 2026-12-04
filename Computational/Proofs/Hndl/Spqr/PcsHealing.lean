/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Spqr.BrokenDhPqReduction -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.Spqr.Defs
public import Computational.Proofs.Hndl.Spqr.SingleUseBase
import Computational.Proofs.GameHop.Rnd
import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# Post-Compromise Healing (PCS) Under Broken Classical DH

Proves that after a **full session state compromise** at epoch `t_corr` (leaking both parties'
hybrid CKA states and the full root-chain state, plus adversarial coin control up to `t_corr`),
AND with **ALL classical X25519 ratchet scalars unconditionally exposed at every epoch** via
`revealDh`, once a single honest uncorrupted SPQR ML-KEM-768 epoch completes (`t_heal = t_corr + 2`
after fresh ML-KEM key generation at `t_corr + 1`):

1. **Single-Epoch Root-Key Healing (`pcsRootHealAdvantage_le_brokenDh`):**
   The healed `(rk', out')` derived via `rootStep rk I_{t_heal}` is indistinguishable from uniform
   up to `ε_mlkem_cca + ε_spqr_prf + δ_mlkem + ε_root_prf`, via straight-line reductions making
   `0` decapsulation probes and `≤ 1` PRF query each.
2. **Full Multi-Step `PRFPRNG` Post-Compromise Healing (`pcsPrfPrngHealAdvantage_le_brokenDh`):**
   Every post-heal epoch output (`t ≥ t_corr + 2`) of `prng.up` is simultaneously indistinguishable
   from uniform up to `ε_mlkem_cca + ε_spqr_prf + δ_mlkem + Adv^{PRF-PRNG}_prng`.
3. **Concrete Signal Root-KDF & SPQR V1 Chain Corollaries:**
   Specialized bounds for `CryptoGames.Ratchet.rootKdf`, `spqrChainNextRootStep`, and
   `hybridRootPRNG`.
4. **Receiver-Side Root-Key Agreement (`pcsReceiverRootKeyAgrees_prob_le_delta`):**
   Sender and receiver derive identical healed `(rk', out')` except with probability `≤ δ_mlkem`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.Spqr.PcsHealing

open OracleSpec OracleComp
open scoped ENNReal
open CryptoGames (MACScheme PRFPRNG Party)
open CryptoGames.CKA (DHFun GameState)
open CryptoGames.CKA.DDH (State)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (Bytes MlKem)
open Computational.Proofs.GameHop.Rnd (evalDistEq_uniformSample_prod)
open Computational.Proofs.Hndl.Spqr.Defs
  (MlKemSeed MlKemRand MlKemSS HybridKey HybridState HybridCoins HybridMsg hybridCkaScheme
   spqrChainNextRootStep hybridRootPRNG
   mlkemIndCcaAdvantage spqrKdfPrf
   RevealDhSpec RevealDhAdversary RevealDhState liftCkaImpl revealDhChallImpl
   revealDhExposureImpl revealDhOracleImpl revealDhBranch revealDhAdvantage
   revealDhAdvantage_eq_boolDist isProbeQuery
   PcsRootHealSpec PcsRootHealAdv PcsRootHealState pcsRootHealOracleImpl pcsRootHealBranch
   pcsRootHealAdvantage pcsRootHealAdvantage_eq_boolDist rootHealPrf
   PcsPrfPrngSpec PcsPrfPrngAdv PcsPrfPrngState pcsPrfPrngOracleImpl pcsPrfPrngHealBranch
   pcsPrfPrngHealAdvantage pcsPrfPrngHealAdvantage_eq_boolDist)
open Computational.Proofs.Hndl.Spqr.SingleUseBase
  (boolDist_triangle evalDistEq_simulateQ_run'_of_map eager_eq_lazy_single_use
   hybridCka_epoch_agrees hybridCka_epoch_disagree_prob_le_delta
   PingPongInv pingPongInv_init pingPongInv_afterSend pingPongInv_afterReceive
   simulateQ_simulateQ simulateQ_query_apply)
open Computational.Proofs.Hndl.Spqr.BrokenDhPqReduction
  (liftProbTo redMlKemCca redSpqrKdfPrf prfAdvantage_eq_boolDist revealDhAdvantage_le_pq
   redMlKemCca_decaps_query_bound)

/-! ## 1. Local Helpers -/

private theorem liftM_self {m : Type → Type} {α : Type} (x : m α) :
    (liftM x : m α) = x := rfl

private theorem map_snd_id {α β : Type} (p : ProbComp (α × β)) :
    (fun z => (z.1, id z.2)) <$> p = p := by
  simp

private theorem liftM_stateT_run {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (x : m α) (s : σ) :
    (liftM x : StateT σ m α).run s = x >>= fun a => pure (a, s) := rfl

private theorem liftTarget_ofLift_run {σ : Type} (u : ℕ) (s : σ) :
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) u).run s =
      (query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s) := rfl

private theorem mem_support_liftTarget_ofLift_run {σ : Type} {u : ℕ} {s : σ}
    {z : unifSpec.Range u × σ}
    (hz : z ∈ support (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) u).run s)) :
    z.2 = s := by
  change z ∈ support ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s)) at hz
  simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
  rcases hz with ⟨_, _, rfl⟩
  rfl

private theorem liftCkaImpl_run {Sc Pt ι : Type} {S : OracleSpec ι}
    (impl : QueryImpl S (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp))
    (q : S.Domain) (s : RevealDhState Sc Pt) :
    (liftCkaImpl impl q).run s =
      (impl q).run s.base >>= fun z => pure (z.1, { s with base := z.2 }) := by
  simp [liftCkaImpl]

private theorem evalDistEq_bind_swap {α β γ : Type} (p : ProbComp α) (q : ProbComp β)
    (f : α → β → ProbComp γ) :
    (do let a ← p; let b ← q; f a b) =ᵈ (do let b ← q; let a ← p; f a b) := by
  let : MeasurableSpace γ := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap p q f)

private theorem evalDistEq_bind_const_sample {α β : Type} [SampleableType α] (p : ProbComp β) :
    (do let _ ← ($ᵗ α : ProbComp α); p) =ᵈ p := by
  let : MeasurableSpace β := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const ($ᵗ α : ProbComp α) p)

private theorem simulateQ_stateT_liftProbTo {ι σ : Type} {S : OracleSpec.{0, 0} ι} {α : Type}
    (dec : QueryImpl S (StateT σ ProbComp)) (p : ProbComp α) (s : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + dec)
      (liftProbTo p)).run s = (·, s) <$> p := by
  unfold liftProbTo
  rw [simulateQ_simulateQ]
  have hfun : (fun q => simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + dec)
      (query (spec := unifSpec + S) (.inl q))) =
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) := by
    funext q
    rw [simulateQ_query_apply]
    rfl
  rw [hfun]
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u k ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    simp only [StateT.run_bind, map_bind]
    change ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s)) >>=
        (fun p => (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp))
          (k p.1)).run p.2) = _
    simp only [bind_assoc, pure_bind]
    exact bind_congr fun r => ih r

private theorem isQueryBoundP_query_bind {ι α : Type} {spec : OracleSpec.{0, 0} ι}
    {p : ι → Prop} [DecidablePred p] (t : spec.Domain) (mx : spec.Range t → OracleComp spec α)
    (n : ℕ) :
    OracleComp.IsQueryBoundP (query (spec := spec) t >>= mx) p n ↔
      (¬ p t ∨ 0 < n) ∧ ∀ u, OracleComp.IsQueryBoundP (mx u) p (if p t then n - 1 else n) :=
  Iff.rfl

private theorem isQueryBoundP_liftProbTo_pred {ι : Type} {S : OracleSpec.{0, 0} ι} {α : Type}
    {p : (unifSpec + S).Domain → Prop} [DecidablePred p]
    (hp : ∀ u, ¬ p (.inl u)) (c : ProbComp α) (n : ℕ) :
    OracleComp.IsQueryBoundP (liftProbTo (S := S) c) p n := by
  unfold liftProbTo
  induction c using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u k ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    change OracleComp.IsQueryBoundP ((query (spec := unifSpec + S) (.inl u) :
      OracleComp (unifSpec + S) _) >>= fun r =>
      simulateQ (fun u => query (spec := unifSpec + S) (.inl u)) (k r)) p n
    rw [isQueryBoundP_query_bind]
    exact ⟨Or.inl (hp u), fun r => by simp only [hp u, ↓reduceIte]; exact ih r⟩

private theorem epoch_eq_max_of_canSend {St Msg : Type} {s : GameState St Msg} {P : Party}
    (hcs : s.canSend P = true) : s.epoch P = max (s.epoch .A) (s.epoch .B) := by
  have heq : s.epoch P = s.epoch P.other := by
    simp only [GameState.canSend, Bool.and_eq_true, beq_iff_eq] at hcs
    exact hcs.1
  cases P <;> simp [Party.other] at heq <;> simp [heq]

private theorem epoch_other_le_max {epoch : Party → ℕ} (P : Party) :
    epoch P.other ≤ max (epoch .A) (epoch .B) := by
  cases P <;> simp [Party.other]

private theorem max_update_eq_of_le {epoch : Party → ℕ} {P : Party} {n k : ℕ}
    (h1 : max (epoch .A) (epoch .B) < k) (h2 : n < k) :
    max (Function.update epoch P n .A) (Function.update epoch P n .B) < k := by
  cases P <;> simp [Function.update] <;> omega

private theorem max_update_ge_of_ge {epoch : Party → ℕ} {P : Party} {n k : ℕ}
    (h1 : k ≤ max (epoch .A) (epoch .B)) (h2 : epoch P ≤ n) :
    k ≤ max (Function.update epoch P n .A) (Function.update epoch P n .B) := by
  cases P <;> simp [Function.update] <;> omega

private theorem max_update_self_ge {epoch : Party → ℕ} {P : Party} {n : ℕ} :
    n ≤ max (Function.update epoch P n .A) (Function.update epoch P n .B) := by
  cases P <;> simp [Function.update]

private theorem max_afterSend_le_succ {St Msg : Type} {s : GameState St Msg} {P : Party}
    {γ : St} {T : Msg} (hcs : s.canSend P = true) :
    max ((s.afterSend P γ T).epoch .A) ((s.afterSend P γ T).epoch .B) =
      max (s.epoch .A) (s.epoch .B) + 1 := by
  have hm := epoch_eq_max_of_canSend hcs
  cases P <;> simp [GameState.afterSend, Function.update] <;> omega

private theorem max_afterReceive_eq {St Msg : Type} {s : GameState St Msg} {P : Party} {γ : St}
    (hcr : s.canReceive P = true) :
    max ((s.afterReceive P γ).epoch .A) ((s.afterReceive P γ).epoch .B) =
      max (s.epoch .A) (s.epoch .B) := by
  have hcrEq : s.epoch P.other = s.epoch P + 1 := by
    simpa [GameState.canReceive] using hcr
  cases P <;> simp [GameState.afterReceive, Function.update, Party.other] at hcrEq ⊢ <;> omega

/-! ## 2. Single-Epoch Post-Compromise Root-Key Healing Under Broken Classical DH -/

section PcsRootHeal

variable {Sc Pt CKey RKey OutKey : Type} [Zero Pt] [DecidableEq RKey]
  [SampleableType Sc] [SampleableType CKey] [SampleableType RKey] [SampleableType OutKey]

/-- Straight-line reduction from `PcsRootHealAdv` at corruption epoch `t_corr` to the single-epoch
broken-DH hybrid CKA game (`RevealDhSpec`) at challenge epoch `tStar = t_corr + 2`. -/
@[expose] def pcsToRevealDhImpl (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ) :
    QueryImpl (unifSpec + PcsRootHealSpec Sc Pt RKey OutKey)
      (StateT ((Party → ℕ) × RKey) (OracleComp (unifSpec + RevealDhSpec Sc Pt CKey)))
  | .inl u =>
    StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey) (.inl u) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) _)
  | .inr (.inl (.inl (.inl (.inl (.inl P))))) => do
    let st : (Party → ℕ) × RKey ← get
    if decide (t_corr + 2 ≤ st.1 P + 1) then return none
    let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
      (.inr (.inl (.inl (.inl (.inl (.inl (.inl P))))))) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridMsg Pt × CKey)))
    match res with
    | none => return none
    | some (T, I) =>
      let out := rootStep st.2 I
      set (Function.update st.1 P (st.1 P + 1), out.1)
      return some (T, out.1, out.2)
  | .inr (.inl (.inl (.inl (.inl (.inr ⟨P, r⟩))))) => do
    let st : (Party → ℕ) × RKey ← get
    let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
      (.inr (.inl (.inl (.inl (.inl (.inl (.inr ⟨P, r⟩))))))) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridMsg Pt × CKey)))
    match res with
    | none => return none
    | some (T, I) =>
      let out := rootStep st.2 I
      set (Function.update st.1 P (st.1 P + 1), out.1)
      return some (T, out.1, out.2)
  | .inr (.inl (.inl (.inl (.inr P)))) => do
    let st : (Party → ℕ) × RKey ← get
    let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
      (.inr (.inl (.inl (.inl (.inr P))))) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option Unit))
    match res with
    | none => return none
    | some () =>
      set (Function.update st.1 P (st.1 P + 1), st.2)
      return some ()
  | .inr (.inl (.inl (.inr ()))) => do
    let st : (Party → ℕ) × RKey ← get
    if decide (max (st.1 .A) (st.1 .B) ≤ t_corr) then
      let stA ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
        (.inr (.inl (.inl (.inr .A)))) :
        OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridState Sc Pt)))
      let stB ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
        (.inr (.inl (.inl (.inr .B)))) :
        OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridState Sc Pt)))
      match stA, stB with
      | some gA, some gB => return some (st.2, gA, gB)
      | _, _ => return none
    else
      return none
  | .inr (.inl (.inr P)) =>
    StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey) (.inr (.inl (.inr P))) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (State Sc Pt))
  | .inr (.inr P) => do
    let st : (Party → ℕ) × RKey ← get
    let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
      (.inr (.inl (.inl (.inl (.inl (.inr P)))))) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridMsg Pt × CKey)))
    match res with
    | none => return none
    | some (T, I) =>
      let out := rootStep st.2 I
      set (Function.update st.1 P (st.1 P + 1), out.1)
      return some (T, out.1, out.2)

/-- Broken-DH CKA adversary extracted from `PcsRootHealAdv` for Hop 1 (`tStar = t_corr + 2`). -/
@[expose] def pcsToRevealDhRed (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) : RevealDhAdversary Sc Pt CKey :=
  (do
    let rk₀ ← liftProbTo (S := RevealDhSpec Sc Pt CKey) ($ᵗ RKey : ProbComp RKey)
    (simulateQ (pcsToRevealDhImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) rootStep t_corr) A).run'
      (fun _ => 0, rk₀) :
    OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) Bool)

omit [Zero Pt] [DecidableEq RKey] [SampleableType Sc] [SampleableType CKey] [SampleableType OutKey] in
/-- `pcsToRevealDhRed` issues zero `probeDecaps` queries (hence `redMlKemCca` issues zero
ML-KEM decapsulation queries when composed with it). -/
theorem pcsToRevealDhRed_zero_probe_queries (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    OracleComp.IsQueryBoundP
      (pcsToRevealDhRed (Sc := Sc) (Pt := Pt) (CKey := CKey) rootStep t_corr A)
      (isProbeQuery (Sc := Sc) (Pt := Pt) (CKey := CKey)) 0 := by
  unfold pcsToRevealDhRed
  have hmain : ∀ {α : Type} (oa : OracleComp (unifSpec + PcsRootHealSpec Sc Pt RKey OutKey) α)
      (st : (Party → ℕ) × RKey),
      OracleComp.IsQueryBoundP
        ((simulateQ (pcsToRevealDhImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) rootStep t_corr) oa).run st)
        (isProbeQuery (Sc := Sc) (Pt := Pt) (CKey := CKey)) 0 := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro st; simp
    | query_bind t k ih =>
      intro st
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        liftM_self, StateT.run_bind]
      rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
      · simp only [pcsToRevealDhImpl, StateT.run_lift, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind]
        exact ⟨Or.inl (by simp [isProbeQuery]), fun _ => by simp [isProbeQuery]; exact ih _ _⟩
      · simp only [pcsToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : decide (t_corr + 2 ≤ st.1 P + 1) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none st
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          rw [isQueryBoundP_query_bind]
          refine ⟨Or.inl (by simp [isProbeQuery]), fun res => ?_⟩
          simp only [isProbeQuery, ↓reduceIte]
          cases res with
          | none => simp only [StateT.run_pure, pure_bind]; exact ih none st
          | some p => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; exact ih _ _
      · simp only [pcsToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
          bind_assoc]
        rw [isQueryBoundP_query_bind]
        refine ⟨Or.inl (by simp [isProbeQuery]), fun res => ?_⟩
        simp only [isProbeQuery, ↓reduceIte]
        cases res with
        | none => simp only [StateT.run_pure, pure_bind]; exact ih none st
        | some p => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; exact ih _ _
      · simp only [pcsToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
          bind_assoc]
        rw [isQueryBoundP_query_bind]
        refine ⟨Or.inl (by simp [isProbeQuery]), fun res => ?_⟩
        simp only [isProbeQuery, ↓reduceIte]
        cases res with
        | none => simp only [StateT.run_pure, pure_bind]; exact ih none st
        | some u => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; exact ih _ _
      · simp only [pcsToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : decide (max (st.1 .A) (st.1 .B) ≤ t_corr) = true
        · simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          rw [isQueryBoundP_query_bind]
          refine ⟨Or.inl (by simp [isProbeQuery]), fun stA => ?_⟩
          simp only [isProbeQuery, ↓reduceIte]
          rw [isQueryBoundP_query_bind]
          refine ⟨Or.inl (by simp [isProbeQuery]), fun stB => ?_⟩
          simp only [isProbeQuery, ↓reduceIte]
          cases stA <;> cases stB <;> simp only [StateT.run_pure, pure_bind] <;> exact ih _ _
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none st
      · simp only [pcsToRevealDhImpl, StateT.run_lift, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind]
        exact ⟨Or.inl (by simp [isProbeQuery]), fun _ => by simp [isProbeQuery]; exact ih _ _⟩
      · simp only [pcsToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
          bind_assoc]
        rw [isQueryBoundP_query_bind]
        refine ⟨Or.inl (by simp [isProbeQuery]), fun res => ?_⟩
        simp only [isProbeQuery, ↓reduceIte]
        cases res with
        | none => simp only [StateT.run_pure, pure_bind]; exact ih none st
        | some p => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; exact ih _ _
  refine (OracleComp.isQueryBoundP_bind (m := 0) (n := 0)
    (isQueryBoundP_liftProbTo_pred (fun _ => by simp [isProbeQuery]) _ 0)
    (fun rk₀ _ => ?_)).mono (by omega)
  change OracleComp.IsQueryBoundP (Prod.fst <$>
    (simulateQ (pcsToRevealDhImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) rootStep t_corr) A).run
      (fun _ => 0, rk₀)) _ 0
  rw [map_eq_bind_pure_comp]
  exact (OracleComp.isQueryBoundP_bind (m := 0) (n := 0) (hmain A (fun _ => 0, rk₀))
    (fun _ _ => by simp)).mono (by omega)

/-- Straight-line reduction from `PcsRootHealAdv` at `t_corr` to `rootHealPrf rootStep` (PRF keyed
by the uniform post-heal CKA key `I' ← $ᵗ CKey` evaluated once on `rk` at `t_heal = t_corr + 2`). -/
@[expose] def pcsToRootPrfImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ) :
    QueryImpl (unifSpec + PcsRootHealSpec Sc Pt RKey OutKey)
      (StateT (PcsRootHealState Sc Pt RKey)
        (OracleComp (unifSpec + MACScheme.prfSpec RKey (RKey × OutKey))))
  | .inl u =>
    StateT.lift (query (spec := unifSpec + MACScheme.prfSpec RKey (RKey × OutKey)) (.inl u) :
      OracleComp (unifSpec + MACScheme.prfSpec RKey (RKey × OutKey)) _)
  | .inr (.inl (.inl (.inl (.inl (.inl P))))) => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if !(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1) then return none
    let r ← StateT.lift (liftProbTo (S := MACScheme.prfSpec RKey (RKey × OutKey))
      ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)))
    let out := (hybridCkaScheme D K kdf).send (s.cka.st P) r
    let res := rootStep s.rk out.2.2
    set ({ cka := s.cka.afterSend P out.1 out.2.1, rk := res.1 } : PcsRootHealState Sc Pt RKey)
    return some (out.2.1, res.1, res.2)
  | .inr (.inl (.inl (.inl (.inl (.inr ⟨P, r⟩))))) => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if !(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr) then return none
    let out := (hybridCkaScheme D K kdf).send (s.cka.st P) r
    let res := rootStep s.rk out.2.2
    set ({ cka := s.cka.afterSend P out.1 out.2.1, rk := res.1 } : PcsRootHealState Sc Pt RKey)
    return some (out.2.1, res.1, res.2)
  | .inr (.inl (.inl (.inl (.inr P)))) => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if !(s.cka.canReceive P) then return none
    match s.cka.lastMsg with
    | none => return none
    | some T =>
      let recvSt := ((hybridCkaScheme D K kdf).receive (s.cka.st P) T).1
      set ({ s with cka := s.cka.afterReceive P recvSt } : PcsRootHealState Sc Pt RKey)
      return some ()
  | .inr (.inl (.inl (.inr ()))) => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) then
      return some (s.rk, s.cka.st .A, s.cka.st .B)
    else return none
  | .inr (.inl (.inr P)) => do
    let s : PcsRootHealState Sc Pt RKey ← get
    return (s.cka.st P).1
  | .inr (.inr P) => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if !(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2 then return none
    let r ← StateT.lift (liftProbTo (S := MACScheme.prfSpec RKey (RKey × OutKey))
      ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)))
    let out := (hybridCkaScheme D K kdf).send (s.cka.st P) r
    let res ← StateT.lift (query (spec := unifSpec + MACScheme.prfSpec RKey (RKey × OutKey))
      (.inr s.rk) : OracleComp (unifSpec + MACScheme.prfSpec RKey (RKey × OutKey)) (RKey × OutKey))
    set ({ cka := s.cka.afterSend P out.1 out.2.1, rk := res.1 } : PcsRootHealState Sc Pt RKey)
    return some (out.2.1, res.1, res.2)

/-- PRF adversary against `rootHealPrf rootStep` extracted from `PcsRootHealAdv` for Hop 2. -/
@[expose] def pcsToRootPrfRed (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    MACScheme.PRFAdversary RKey (RKey × OutKey) :=
  (do
    let k ← liftProbTo (S := MACScheme.prfSpec RKey (RKey × OutKey))
      ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
    let rk₀ ← liftProbTo (S := MACScheme.prfSpec RKey (RKey × OutKey))
      ($ᵗ RKey : ProbComp RKey)
    (simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) A).run'
      { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ } :
    OracleComp (unifSpec + MACScheme.prfSpec RKey (RKey × OutKey)) Bool)

omit [DecidableEq RKey] [SampleableType CKey] [SampleableType OutKey] in
/-- `pcsToRootPrfRed` makes at most `1` PRF query (strictly at the single healing epoch
`t_heal = t_corr + 2`). -/
theorem pcsToRootPrfRed_at_most_one_query (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    OracleComp.IsQueryBoundP (pcsToRootPrfRed D K kdf rootStep t_corr A)
      (fun q => q.isRight = true) 1 := by
  let qRem : PcsRootHealState Sc Pt RKey → ℕ :=
    fun s => if t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B) then 0 else 1
  have hmain : ∀ {α : Type} (oa : OracleComp (unifSpec + PcsRootHealSpec Sc Pt RKey OutKey) α)
      (s : PcsRootHealState Sc Pt RKey),
      OracleComp.IsQueryBoundP
        ((simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) oa).run s)
        (fun q => q.isRight = true) (qRem s) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro s; simp
    | query_bind t k ih =>
      intro s
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        liftM_self, StateT.run_bind]
      rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
      · simp only [pcsToRootPrfImpl, StateT.run_lift, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind]
        exact ⟨Or.inl (by simp), fun _ => by simp; exact ih _ s⟩
      · simp only [pcsToRootPrfImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none s
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind]
          refine (OracleComp.isQueryBoundP_bind (n := 0) (m := qRem s)
            (isQueryBoundP_liftProbTo_pred (fun _ => by simp) _ 0)
            (fun r _ => (ih _ _).mono ?_)).mono (by omega)
          dsimp only [qRem]
          by_cases hge : t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B)
          · have hge' := max_update_ge_of_ge (P := P) (n := s.cka.epoch P + 1) hge (Nat.le_succ _)
            simp [GameState.afterSend, hge, hge']
          · split_ifs <;> omega
      · simp only [pcsToRootPrfImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none s
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
          refine (ih _ _).mono ?_
          dsimp only [qRem]
          by_cases hge : t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B)
          · have hge' := max_update_ge_of_ge (P := P) (n := s.cka.epoch P + 1) hge (Nat.le_succ _)
            simp [GameState.afterSend, hge, hge']
          · split_ifs <;> omega
      · simp only [pcsToRootPrfImpl, StateT.run_bind, StateT.run_get, pure_bind]
        cases hcr : s.cka.canReceive P
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none s
        · cases hm : s.cka.lastMsg
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
            exact ih none s
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind]
            refine (ih _ _).mono ?_
            dsimp only [qRem]
            by_cases hge : t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B)
            · have hge' := max_update_ge_of_ge (P := P) (n := s.cka.epoch P + 1) hge (Nat.le_succ _)
              simp [GameState.afterReceive, hge, hge']
            · split_ifs <;> omega
      · simp only [pcsToRootPrfImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind] <;>
          exact ih _ s
      · simp only [pcsToRootPrfImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
        exact ih _ s
      · simp only [pcsToRootPrfImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none s
        · have hcs : s.cka.canSend P = true := by cases h : s.cka.canSend P <;> simp_all
          have heq : s.cka.epoch P + 1 = t_corr + 2 := by
            have hne : (s.cka.epoch P + 1 != t_corr + 2) = false := by
              cases h : (s.cka.epoch P + 1 != t_corr + 2) <;> simp_all
            simpa [bne_iff_ne] using hne
          have hm := epoch_eq_max_of_canSend hcs
          have hq1 : qRem s = 1 := by dsimp only [qRem]; rw [← hm]; simp; omega
          simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind]
          rw [hq1]
          refine (OracleComp.isQueryBoundP_bind (n := 0) (m := 1)
            (isQueryBoundP_liftProbTo_pred (fun _ => by simp) _ 0) (fun r _ => ?_)).mono (by omega)
          rw [isQueryBoundP_query_bind]
          refine ⟨Or.inr (by omega), fun res => ?_⟩
          simp only [Sum.isRight_inr, ↓reduceIte, Nat.sub_self]
          have hq0 : qRem { cka := s.cka.afterSend P ((hybridCkaScheme D K kdf).send (s.cka.st P) r).1 ((hybridCkaScheme D K kdf).send (s.cka.st P) r).2.1, rk := res.1 } = 0 := by
            dsimp only [qRem, GameState.afterSend]
            have hge := max_update_self_ge (epoch := s.cka.epoch) (P := P) (n := s.cka.epoch P + 1)
            simp; omega
          rw [← hq0]
          exact ih _ _
  unfold pcsToRootPrfRed
  refine (OracleComp.isQueryBoundP_bind (n := 0) (m := 1)
    (isQueryBoundP_liftProbTo_pred (fun _ => by simp) _ 0) (fun k _ => ?_)).mono (by omega)
  refine (OracleComp.isQueryBoundP_bind (n := 0) (m := 1)
    (isQueryBoundP_liftProbTo_pred (fun _ => by simp) _ 0) (fun rk₀ _ => ?_)).mono (by omega)
  change OracleComp.IsQueryBoundP (Prod.fst <$>
    (simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) A).run
      { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ }) _ 1
  rw [map_eq_bind_pure_comp]
  have hqInit : qRem { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ } = 1 := by
    simp [qRem, CryptoGames.CKA.initState]
  refine (OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (hqInit ▸ hmain A _)
    (fun _ _ => by simp)).mono (by omega)

/-- Intermediate lazy oracle for `pcsRootHeal` parameterized by the healing-epoch `(rk', ok')`
generator `healFn : RKey → CKey → ProbComp (RKey × OutKey)`. -/
private def pcsRootHealCustomImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (healFn : RKey → CKey → ProbComp (RKey × OutKey)) :
    QueryImpl (unifSpec + PcsRootHealSpec Sc Pt RKey OutKey)
      (StateT (PcsRootHealState Sc Pt RKey) ProbComp)
  | .inl u =>
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (PcsRootHealState Sc Pt RKey) ProbComp) u
  | .inr (.inl (.inl (.inl (.inl (.inl P))))) => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if !(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1) then return none
    let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let out := (hybridCkaScheme D K kdf).send (s.cka.st P) r
    let res := rootStep s.rk out.2.2
    set ({ cka := s.cka.afterSend P out.1 out.2.1, rk := res.1 } : PcsRootHealState Sc Pt RKey)
    return some (out.2.1, res.1, res.2)
  | .inr (.inl (.inl (.inl (.inl (.inr ⟨P, r⟩))))) => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if !(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr) then return none
    let out := (hybridCkaScheme D K kdf).send (s.cka.st P) r
    let res := rootStep s.rk out.2.2
    set ({ cka := s.cka.afterSend P out.1 out.2.1, rk := res.1 } : PcsRootHealState Sc Pt RKey)
    return some (out.2.1, res.1, res.2)
  | .inr (.inl (.inl (.inl (.inr P)))) => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if !(s.cka.canReceive P) then return none
    match s.cka.lastMsg with
    | none => return none
    | some T =>
      let recvSt := ((hybridCkaScheme D K kdf).receive (s.cka.st P) T).1
      set ({ s with cka := s.cka.afterReceive P recvSt } : PcsRootHealState Sc Pt RKey)
      return some ()
  | .inr (.inl (.inl (.inr ()))) => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) then
      return some (s.rk, s.cka.st .A, s.cka.st .B)
    else return none
  | .inr (.inl (.inr P)) => do
    let s : PcsRootHealState Sc Pt RKey ← get
    return (s.cka.st P).1
  | .inr (.inr P) => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if !(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2 then return none
    let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let out := (hybridCkaScheme D K kdf).send (s.cka.st P) r
    let res ← liftM (healFn s.rk out.2.2)
    set ({ cka := s.cka.afterSend P out.1 out.2.1, rk := res.1 } : PcsRootHealState Sc Pt RKey)
    return some (out.2.1, res.1, res.2)

private def pcsRootHealCustomBranch (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (healFn : RKey → CKey → ProbComp (RKey × OutKey))
    (A : PcsRootHealAdv Sc Pt RKey OutKey) : ProbComp Bool := do
  let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
  let rk₀ ← ($ᵗ RKey : ProbComp RKey)
  (simulateQ (pcsRootHealCustomImpl D K kdf rootStep t_corr healFn) A).run'
    { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ }

omit [DecidableEq RKey] [SampleableType OutKey] in
/-- Hop 1 equivalence: `revealDhBranch ... b (pcsToRevealDhRed ...)` equals
`pcsRootHealCustomBranch` with real `rootStep` (`b = false`) or uniform `I' ← $ᵗ CKey` (`b = true`). -/
private theorem revealDhBranch_pcsToRevealDh_eq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ) (b : Bool)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    revealDhBranch D K kdf 1 (t_corr + 2) b (pcsToRevealDhRed rootStep t_corr A) =ᵈ
      pcsRootHealCustomBranch D K kdf rootStep t_corr
        (if b then fun rk _ => do let I' ← ($ᵗ CKey : ProbComp CKey); pure (rootStep rk I')
         else fun rk I => pure (rootStep rk I)) A := by
  unfold revealDhBranch pcsToRevealDhRed pcsRootHealCustomBranch
  refine EvalDistEq.bind_right _ fun k => ?_
  let outer : QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey)
      (StateT (RevealDhState Sc Pt) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RevealDhState Sc Pt) ProbComp)
      + revealDhOracleImpl D K kdf 1 (t_corr + 2)
  change (simulateQ outer (liftProbTo ($ᵗ RKey : ProbComp RKey) >>= fun rk₀ =>
      (simulateQ (pcsToRevealDhImpl rootStep t_corr) A).run' (fun _ => 0, rk₀))).run'
      { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b } =ᵈ _
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, outer, simulateQ_stateT_liftProbTo,
    bind_map_left, map_bind]
  refine EvalDistEq.bind_right _ fun rk₀ => ?_
  change (simulateQ outer ((simulateQ (pcsToRevealDhImpl rootStep t_corr) A).run'
      (fun _ => 0, rk₀))).run'
      { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b } =ᵈ _
  have hflat : (simulateQ outer
      ((simulateQ (pcsToRevealDhImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) rootStep t_corr) A).run'
        (fun _ => 0, rk₀))).run'
      { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b } =
      (simulateQ (outer.mapStateTBase
        (pcsToRevealDhImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) rootStep t_corr)).flattenStateT A).run'
        ((fun _ => 0, rk₀), { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b }) := by
    rw [QueryImpl.simulateQ_mapStateTBase_run']
    exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
  rw [hflat]
  let Inv : ((Party → ℕ) × RKey) × RevealDhState Sc Pt → Prop :=
    fun p => p.1.1 = p.2.base.epoch ∧ p.2.base.b = b
  let φ : ((Party → ℕ) × RKey) × RevealDhState Sc Pt → PcsRootHealState Sc Pt RKey :=
    fun p => { cka := { p.2.base with b := false }, rk := p.1.2 }
  refine evalDistEq_simulateQ_run'_of_map _ _ Inv φ
    (fun t ⟨⟨ep, rk⟩, s⟩ hI => ?_) (fun t ⟨⟨ep, rk⟩, s⟩ hI => ?_) A ⟨rfl, rfl⟩
  · rcases hI with ⟨hep, hb⟩
    dsimp only at hep hb
    rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, StateT.run_bind, map_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨w, hw, rfl⟩
      have hw2 := mem_support_liftTarget_ofLift_run hw
      exact ⟨hw2 ▸ hep, hw2 ▸ hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : decide (t_corr + 2 ≤ ep P + 1) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · have hne : (s.base.epoch P + 1 == t_corr + 2) = false := by
          simp only [beq_eq_false_iff_ne]; rw [← hep]; simp at h1; omega
        simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
          simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
          StateT.run_get, pure_bind, hne, Bool.or_false] at hz
        cases hcs : s.base.canSend P
        · simp only [hcs, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
            map_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hep, hb⟩
        · simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
            simulateQ_pure, map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          exact ⟨by simp [GameState.afterSend, hep], hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind,
        simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
        CryptoGames.CKA.sendWithAdversaryCoinsImpl] at hz
      by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ t_corr + 2)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
        rcases hz with rfl
        exact ⟨by simp [GameState.afterSend, hep], hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind,
        simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
        CryptoGames.CKA.receiveImpl] at hz
      cases hcr : s.base.canReceive P
      · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
          map_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · cases hm : s.base.lastMsg
        · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
            simulateQ_pure, map_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hep, hb⟩
        · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
          rcases hz with rfl
          exact ⟨by simp [GameState.afterReceive, hep], hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : decide (max (ep .A) (ep .B) ≤ t_corr) = true
      · have hall : s.base.allowCorr (t_corr + 2) = true := by
          simp only [GameState.allowCorr, ← hep, decide_eq_true_eq] at h1 ⊢; omega
        simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
          simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl, StateT.run_get,
          hall, Bool.true_or, StateT.run_pure, pure_bind, map_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl,
        revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
        map_pure, mem_support_pure_iff] at hz
      rcases hz with rfl; exact ⟨hep, hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind,
        simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, revealDhChallImpl] at hz
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != t_corr + 2) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · cases hb' : s.base.b <;>
          simp only [h1, hb', Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure, map_bind,
            map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
        · rcases hz with ⟨_, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
        · rcases hz with ⟨_, _, _, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
  · rcases hI with ⟨hep, hb⟩
    dsimp only at hep hb
    rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        pcsRootHealCustomImpl, QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind,
        simulateQ_pure, simulateQ_query_apply, outer, StateT.run_bind, map_bind]
      exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hcsEq : ({ s.base with b := false }.canSend P) = s.base.canSend P := rfl
      have hepEq : ({ s.base with b := false }.epoch P) = ep P := by simp [hep]
      rw [hcsEq, hepEq]
      by_cases h1 : decide (t_corr + 2 ≤ ep P + 1) = true
      · simp only [h1, ↓reduceIte, Bool.or_true, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · have hne : (s.base.epoch P + 1 == t_corr + 2) = false := by
          simp only [beq_eq_false_iff_ne]; rw [← hep]; simp at h1; omega
        simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.or_false, StateT.run_bind,
          StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
          QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
          CryptoGames.CKA.sendImpl, StateT.run_get, pure_bind, hne]
        cases hcs : s.base.canSend P
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
            map_pure]
          exact EvalDistEq.rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
            simulateQ_pure, map_bind, map_pure, GameState.afterSend]
          exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
        simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
        CryptoGames.CKA.sendWithAdversaryCoinsImpl]
      have hcsEq : ({ s.base with b := false }.canSend P) = s.base.canSend P := rfl
      have hleEq : decide ({ s.base with b := false }.epoch P + 1 ≤ t_corr) =
          decide (s.base.epoch P + 1 + 2 ≤ t_corr + 2) := by
        simp
      rw [hcsEq, hleEq]
      by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ t_corr + 2)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, simulateQ_pure, map_pure, GameState.afterSend]
        exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
        simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
        CryptoGames.CKA.receiveImpl]
      have hcrEq : ({ s.base with b := false }.canReceive P) = s.base.canReceive P := rfl
      have hmEq : ({ s.base with b := false }.lastMsg) = s.base.lastMsg := rfl
      rw [hcrEq, hmEq]
      cases hcr : s.base.canReceive P
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · cases hm : s.base.lastMsg
        · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
            simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
        · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, simulateQ_pure, map_pure, GameState.afterReceive]
          exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hepA : ({ s.base with b := false }.epoch .A) = ep .A := by simp [hep]
      have hepB : ({ s.base with b := false }.epoch .B) = ep .B := by simp [hep]
      rw [hepA, hepB]
      by_cases h1 : decide (max (ep .A) (ep .B) ≤ t_corr) = true
      · have hall : s.base.allowCorr (t_corr + 2) = true := by
          simp only [GameState.allowCorr, ← hep, decide_eq_true_eq] at h1 ⊢; omega
        simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
          simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl, StateT.run_get,
          hall, Bool.true_or, StateT.run_pure, pure_bind, map_pure]
        exact EvalDistEq.rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        pcsRootHealCustomImpl, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhOracleImpl, revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure,
        pure_bind, map_pure]
      exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
        simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, revealDhChallImpl]
      have hcsEq : ({ s.base with b := false }.canSend P) = s.base.canSend P := rfl
      have hepEq : ({ s.base with b := false }.epoch P) = s.base.epoch P := rfl
      rw [hcsEq, hepEq]
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != t_corr + 2) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · cases b
        · simp only [h1, hb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure, map_bind,
            map_pure, GameState.afterSend]
          exact EvalDistEq.rfl
        · simp only [h1, hb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure, map_bind,
            map_pure, GameState.afterSend]
          exact EvalDistEq.rfl

omit [DecidableEq RKey] [SampleableType CKey] in
/-- `pcsRootHealBranch ... false` equals `pcsRootHealCustomBranch` with real `rootStep`. -/
private theorem pcsRootHealBranch_false_eq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    pcsRootHealBranch D K kdf rootStep t_corr false A =ᵈ
      pcsRootHealCustomBranch D K kdf rootStep t_corr (fun rk I => pure (rootStep rk I)) A := by
  unfold pcsRootHealBranch pcsRootHealCustomBranch
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun rk₀ => ?_
  refine evalDistEq_simulateQ_run'_of_map _ _ (fun s => s.cka.b = false) id
    (fun t s hb => ?_) (fun t s hb => ?_) A rfl
  · rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · intro z hz; rw [mem_support_liftTarget_ofLift_run hz]; exact hb
    · intro z hz
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; simpa [GameState.afterSend] using hb
    · intro z hz
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl; simpa [GameState.afterSend] using hb
    · intro z hz
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hcr : s.cka.canReceive P
      · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · cases hm : s.cka.lastMsg
        · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hb
        · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          rcases hz with rfl; simpa [GameState.afterReceive] using hb
    · intro z hz
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, mem_support_pure_iff] at hz <;>
        rcases hz with rfl <;> exact hb
    · intro z hz
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
      rcases hz with rfl; exact hb
    · intro z hz
      simp only [QueryImpl.add_apply_inr, pcsRootHealOracleImpl, StateT.run_bind, StateT.run_get,
        pure_bind] at hz
      by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · simp only [h1, hb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; simpa [GameState.afterSend] using hb
  · rw [map_snd_id]; simp only [id_eq]
    rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · simp only [QueryImpl.add_apply_inl, pcsRootHealCustomImpl]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.add_apply_inr, pcsRootHealOracleImpl, pcsRootHealCustomImpl,
        StateT.run_bind, StateT.run_get, pure_bind]
      by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
      · simp only [h1, ↓reduceIte]; exact EvalDistEq.rfl
      · simp only [h1, hb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
        exact EvalDistEq.rfl

/-- Erased-`rk` oracle for the `b = true` branch of `pcsRootHeal`: once `t_corr + 2 ≤ max epoch`,
`rk` is never read again, so `Option RKey` can be erased to `none` after `challHeal`. -/
private def pcsRootHealErasedImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ) :
    QueryImpl (unifSpec + PcsRootHealSpec Sc Pt RKey OutKey)
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Option RKey) ProbComp)
  | .inl u =>
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Option RKey) ProbComp) u
  | .inr (.inl (.inl (.inl (.inl (.inl P))))) => do
    let s ← get
    if !(s.1.canSend P) || decide (t_corr + 2 ≤ s.1.epoch P + 1) then return none
    match s.2 with
    | none => return none
    | some rk =>
      let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
      let out := (hybridCkaScheme D K kdf).send (s.1.st P) r
      let res := rootStep rk out.2.2
      set (s.1.afterSend P out.1 out.2.1, some res.1)
      return some (out.2.1, res.1, res.2)
  | .inr (.inl (.inl (.inl (.inl (.inr ⟨P, r⟩))))) => do
    let s ← get
    if !(s.1.canSend P) || !decide (s.1.epoch P + 1 ≤ t_corr) then return none
    match s.2 with
    | none => return none
    | some rk =>
      let out := (hybridCkaScheme D K kdf).send (s.1.st P) r
      let res := rootStep rk out.2.2
      set (s.1.afterSend P out.1 out.2.1, some res.1)
      return some (out.2.1, res.1, res.2)
  | .inr (.inl (.inl (.inl (.inr P)))) => do
    let s ← get
    if !(s.1.canReceive P) then return none
    match s.1.lastMsg with
    | none => return none
    | some T =>
      let recvSt := ((hybridCkaScheme D K kdf).receive (s.1.st P) T).1
      set (s.1.afterReceive P recvSt, s.2)
      return some ()
  | .inr (.inl (.inl (.inr ()))) => do
    let s ← get
    if decide (max (s.1.epoch .A) (s.1.epoch .B) ≤ t_corr) then
      match s.2 with
      | none => return none
      | some rk => return some (rk, s.1.st .A, s.1.st .B)
    else return none
  | .inr (.inl (.inr P)) => do
    let s ← get
    return (s.1.st P).1
  | .inr (.inr P) => do
    let s ← get
    if !(s.1.canSend P) || s.1.epoch P + 1 != t_corr + 2 then return none
    let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let out := (hybridCkaScheme D K kdf).send (s.1.st P) r
    let rk' ← liftM ($ᵗ RKey : ProbComp RKey)
    let ok' ← liftM ($ᵗ OutKey : ProbComp OutKey)
    set (s.1.afterSend P out.1 out.2.1, (none : Option RKey))
    return some (out.2.1, rk', ok')

omit [DecidableEq RKey] [SampleableType CKey] in
/-- Both `pcsRootHealBranch ... true` and `pcsRootHealCustomBranch` (with uniform `(rk', ok')`)
agree with `pcsRootHealErasedImpl` because `rk` is never read after `t_heal = t_corr + 2`. -/
private theorem pcsRootHealBranch_true_eq_custom (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    pcsRootHealBranch D K kdf rootStep t_corr true A =ᵈ
      pcsRootHealCustomBranch D K kdf rootStep t_corr
        (fun _ _ => ($ᵗ (RKey × OutKey) : ProbComp (RKey × OutKey))) A := by
  unfold pcsRootHealBranch pcsRootHealCustomBranch
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun rk₀ => ?_
  let φ : PcsRootHealState Sc Pt RKey →
      GameState (HybridState Sc Pt) (HybridMsg Pt) × Option RKey :=
    fun s => ({ s.cka with b := false },
      if max (s.cka.epoch .A) (s.cka.epoch .B) < t_corr + 2 then some s.rk else none)
  have hL : (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (PcsRootHealState Sc Pt RKey) ProbComp) +
        pcsRootHealOracleImpl D K kdf rootStep t_corr) A).run'
      { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k true, rk := rk₀ } =ᵈ
      (simulateQ (pcsRootHealErasedImpl D K kdf rootStep t_corr) A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, some rk₀) := by
    have hinit : φ { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k true, rk := rk₀ } =
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, some rk₀) := by
      simp [φ, CryptoGames.CKA.initState]
    rw [← hinit]
    refine evalDistEq_simulateQ_run'_of_map _ _ (fun s => s.cka.b = true) φ
      (fun t s hb => ?_) (fun t s hb => ?_) A rfl
    · rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
      · intro z hz; rw [mem_support_liftTarget_ofLift_run hz]; exact hb
      · intro z hz
        simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hb
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; simpa [GameState.afterSend] using hb
      · intro z hz
        simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hb
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          rcases hz with rfl; simpa [GameState.afterSend] using hb
      · intro z hz
        simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        cases hcr : s.cka.canReceive P
        · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hb
        · cases hm : s.cka.lastMsg
          · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact hb
          · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
            rcases hz with rfl; simpa [GameState.afterReceive] using hb
      · intro z hz
        simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, mem_support_pure_iff] at hz <;>
          rcases hz with rfl <;> exact hb
      · intro z hz
        simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
          StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · intro z hz
        simp only [QueryImpl.add_apply_inr, pcsRootHealOracleImpl, StateT.run_bind, StateT.run_get,
          pure_bind] at hz
        by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hb
        · simp only [h1, hb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, _, _, _, _, rfl⟩; simpa [GameState.afterSend] using hb
    · rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
      · simp only [φ, QueryImpl.add_apply_inl, pcsRootHealErasedImpl]
        exact EvalDistEq.rfl
      · simp only [φ, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
          pcsRootHealErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        have hcsEq : ({ s.cka with b := false }.canSend P) = s.cka.canSend P := rfl
        have hepEq : ({ s.cka with b := false }.epoch P) = s.cka.epoch P := rfl
        rw [hcsEq, hepEq]
        by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
        · have hcs : s.cka.canSend P = true := by cases h : s.cka.canSend P <;> simp_all
          have hltS : s.cka.epoch P + 1 < t_corr + 2 := by
            by_contra h; simp [show t_corr + 2 ≤ s.cka.epoch P + 1 by omega] at h1
          have hm := epoch_eq_max_of_canSend hcs
          have hlt0 : max (s.cka.epoch .A) (s.cka.epoch .B) < t_corr + 2 := by omega
          have hlt1 : max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
              (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) < t_corr + 2 :=
            max_update_eq_of_le hlt0 hltS
          simp only [h1, Bool.false_eq_true, ↓reduceIte, hlt0, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_bind, map_pure,
            GameState.afterSend, hlt1]
          exact EvalDistEq.rfl
      · simp only [φ, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
          pcsRootHealErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        have hcsEq : ({ s.cka with b := false }.canSend P) = s.cka.canSend P := rfl
        have hepEq : ({ s.cka with b := false }.epoch P) = s.cka.epoch P := rfl
        rw [hcsEq, hepEq]
        by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
        · have hcs : s.cka.canSend P = true := by cases h : s.cka.canSend P <;> simp_all
          have hle : s.cka.epoch P + 1 ≤ t_corr := by by_contra h; simp [h] at h1
          have hm := epoch_eq_max_of_canSend hcs
          have hlt0 : max (s.cka.epoch .A) (s.cka.epoch .B) < t_corr + 2 := by omega
          have hlt1 : max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
              (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) < t_corr + 2 :=
            max_update_eq_of_le hlt0 (by omega)
          simp only [h1, Bool.false_eq_true, ↓reduceIte, hlt0, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, map_pure, GameState.afterSend, hlt1]
          exact EvalDistEq.rfl
      · simp only [φ, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
          pcsRootHealErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        have hcrEq : ({ s.cka with b := false }.canReceive P) = s.cka.canReceive P := rfl
        have hmEq : ({ s.cka with b := false }.lastMsg) = s.cka.lastMsg := rfl
        rw [hcrEq, hmEq]
        cases hcr : s.cka.canReceive P
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
        · cases hm : s.cka.lastMsg
          · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
            exact EvalDistEq.rfl
          · rename_i T
            have hmeq : max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
                (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) =
                max (s.cka.epoch .A) (s.cka.epoch .B) :=
              max_afterReceive_eq (γ := ((hybridCkaScheme D K kdf).receive (s.cka.st P) T).1) hcr
            simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_set, StateT.run_pure, pure_bind, map_pure, hmeq, GameState.afterReceive]
            exact EvalDistEq.rfl
      · simp only [φ, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
          pcsRootHealErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true
        · have hlt0 : max (s.cka.epoch .A) (s.cka.epoch .B) < t_corr + 2 := by
            simp only [decide_eq_true_eq] at h1; omega
          simp only [h1, ↓reduceIte, hlt0, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
          exact EvalDistEq.rfl
      · simp only [φ, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
          pcsRootHealErasedImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
          map_pure]
        exact EvalDistEq.rfl
      · simp only [φ, QueryImpl.add_apply_inr, pcsRootHealOracleImpl, pcsRootHealErasedImpl,
          StateT.run_bind, StateT.run_get, pure_bind]
        have hcsEq : ({ s.cka with b := false }.canSend P) = s.cka.canSend P := rfl
        have hepEq : ({ s.cka with b := false }.epoch P) = s.cka.epoch P := rfl
        rw [hcsEq, hepEq]
        by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
        · have heq : s.cka.epoch P + 1 = t_corr + 2 := by
            have hne : (s.cka.epoch P + 1 != t_corr + 2) = false := by
              cases h : (s.cka.epoch P + 1 != t_corr + 2) <;> simp_all
            simpa [bne_iff_ne] using hne
          have hnotLt : ¬(max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
              (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) < t_corr + 2) := by
            have hge := max_update_self_ge (epoch := s.cka.epoch) (P := P) (n := s.cka.epoch P + 1)
            omega
          simp only [h1, hb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_bind, map_pure,
            GameState.afterSend, hnotLt]
          exact EvalDistEq.rfl
  have hR : (simulateQ (pcsRootHealCustomImpl D K kdf rootStep t_corr
        (fun _ _ => ($ᵗ (RKey × OutKey) : ProbComp (RKey × OutKey)))) A).run'
      { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ } =ᵈ
      (simulateQ (pcsRootHealErasedImpl D K kdf rootStep t_corr) A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, some rk₀) := by
    have hinit : φ { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ } =
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, some rk₀) := by
      simp [φ, CryptoGames.CKA.initState]
    rw [← hinit]
    refine evalDistEq_simulateQ_run'_of_map _ _ (fun _ => True) φ
      (fun _ _ _ _ _ => trivial) (fun t s _ => ?_) A trivial
    rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · simp only [φ, pcsRootHealCustomImpl, pcsRootHealErasedImpl]
      exact EvalDistEq.rfl
    · simp only [φ, pcsRootHealCustomImpl, pcsRootHealErasedImpl, StateT.run_bind, StateT.run_get,
        pure_bind]
      have hcsEq : ({ s.cka with b := false }.canSend P) = s.cka.canSend P := rfl
      have hepEq : ({ s.cka with b := false }.epoch P) = s.cka.epoch P := rfl
      rw [hcsEq, hepEq]
      by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
      · have hcs : s.cka.canSend P = true := by cases h : s.cka.canSend P <;> simp_all
        have hltS : s.cka.epoch P + 1 < t_corr + 2 := by
          by_contra h; simp [show t_corr + 2 ≤ s.cka.epoch P + 1 by omega] at h1
        have hm := epoch_eq_max_of_canSend hcs
        have hlt0 : max (s.cka.epoch .A) (s.cka.epoch .B) < t_corr + 2 := by omega
        have hlt1 : max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
            (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) < t_corr + 2 :=
          max_update_eq_of_le hlt0 hltS
        simp only [h1, Bool.false_eq_true, ↓reduceIte, hlt0, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_bind, map_pure,
          GameState.afterSend, hlt1]
        exact EvalDistEq.rfl
    · simp only [φ, pcsRootHealCustomImpl, pcsRootHealErasedImpl, StateT.run_bind, StateT.run_get,
        pure_bind]
      have hcsEq : ({ s.cka with b := false }.canSend P) = s.cka.canSend P := rfl
      have hepEq : ({ s.cka with b := false }.epoch P) = s.cka.epoch P := rfl
      rw [hcsEq, hepEq]
      by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
      · have hcs : s.cka.canSend P = true := by cases h : s.cka.canSend P <;> simp_all
        have hle : s.cka.epoch P + 1 ≤ t_corr := by by_contra h; simp [h] at h1
        have hm := epoch_eq_max_of_canSend hcs
        have hlt0 : max (s.cka.epoch .A) (s.cka.epoch .B) < t_corr + 2 := by omega
        have hlt1 : max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
            (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) < t_corr + 2 :=
          max_update_eq_of_le hlt0 (by omega)
        simp only [h1, Bool.false_eq_true, ↓reduceIte, hlt0, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, map_pure, GameState.afterSend, hlt1]
        exact EvalDistEq.rfl
    · simp only [φ, pcsRootHealCustomImpl, pcsRootHealErasedImpl, StateT.run_bind, StateT.run_get,
        pure_bind]
      have hcrEq : ({ s.cka with b := false }.canReceive P) = s.cka.canReceive P := rfl
      have hmEq : ({ s.cka with b := false }.lastMsg) = s.cka.lastMsg := rfl
      rw [hcrEq, hmEq]
      cases hcr : s.cka.canReceive P
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
      · cases hm : s.cka.lastMsg
        · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
          exact EvalDistEq.rfl
        · rename_i T
          have hmeq : max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
              (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) =
              max (s.cka.epoch .A) (s.cka.epoch .B) :=
            max_afterReceive_eq (γ := ((hybridCkaScheme D K kdf).receive (s.cka.st P) T).1) hcr
          simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_set, StateT.run_pure, pure_bind, map_pure, hmeq, GameState.afterReceive]
          exact EvalDistEq.rfl
    · simp only [φ, pcsRootHealCustomImpl, pcsRootHealErasedImpl, StateT.run_bind, StateT.run_get,
        pure_bind]
      by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true
      · have hlt0 : max (s.cka.epoch .A) (s.cka.epoch .B) < t_corr + 2 := by
          simp only [decide_eq_true_eq] at h1; omega
        simp only [h1, ↓reduceIte, hlt0, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
        exact EvalDistEq.rfl
    · simp only [φ, pcsRootHealCustomImpl, pcsRootHealErasedImpl, StateT.run_bind, StateT.run_get,
        StateT.run_pure, pure_bind, map_pure]
      exact EvalDistEq.rfl
    · simp only [φ, pcsRootHealCustomImpl, pcsRootHealErasedImpl, StateT.run_bind, StateT.run_get,
        pure_bind]
      have hcsEq : ({ s.cka with b := false }.canSend P) = s.cka.canSend P := rfl
      have hepEq : ({ s.cka with b := false }.epoch P) = s.cka.epoch P := rfl
      rw [hcsEq, hepEq]
      by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
      · have heq : s.cka.epoch P + 1 = t_corr + 2 := by
          have hne : (s.cka.epoch P + 1 != t_corr + 2) = false := by
            cases h : (s.cka.epoch P + 1 != t_corr + 2) <;> simp_all
          simpa [bne_iff_ne] using hne
        have hnotLt : ¬(max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
            (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) < t_corr + 2) := by
          have hge := max_update_self_ge (epoch := s.cka.epoch) (P := P) (n := s.cka.epoch P + 1)
          omega
        simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_bind, map_pure,
          GameState.afterSend, hnotLt]
        refine EvalDistEq.bind_right _ fun r => ?_
        have hprod := (evalDistEq_uniformSample_prod (α := RKey) (β := OutKey)).bind_left
          (fun res : RKey × OutKey =>
            (pure (some (((hybridCkaScheme D K kdf).send (s.cka.st P) r).2.1, res.1, res.2),
              (({ st := Function.update s.cka.st P ((hybridCkaScheme D K kdf).send (s.cka.st P) r).1,
                  epoch := Function.update s.cka.epoch P (s.cka.epoch P + 1),
                  b := false,
                  lastMsg := some ((hybridCkaScheme D K kdf).send (s.cka.st P) r).2.1 } : GameState (HybridState Sc Pt) (HybridMsg Pt)),
               (none : Option RKey))) : ProbComp _))
        simpa only [bind_assoc, pure_bind] using hprod
  exact hL.trans hR.symm

/-- Hop 2 equivalence: `(rootHealPrf rootStep).prfAdvantage (pcsToRootPrfRed ...)` equals
the `boolDist` between `pcsRootHealBranch true` and `pcsRootHealCustomBranch` with uniform
`I' ← $ᵗ CKey`. -/
private theorem hop2_rootHealPrf (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    𝒟[pcsRootHealBranch D K kdf rootStep t_corr true A].boolDist
      𝒟[pcsRootHealCustomBranch D K kdf rootStep t_corr
          (fun rk _ => do let I' ← ($ᵗ CKey : ProbComp CKey); pure (rootStep rk I')) A] =
      (rootHealPrf rootStep).prfAdvantage (pcsToRootPrfRed D K kdf rootStep t_corr A) := by
  rw [prfAdvantage_eq_boolDist, (pcsRootHealBranch_true_eq_custom D K kdf rootStep t_corr A).evalDist_eq]
  let prfOuter : QueryImpl (unifSpec + MACScheme.prfSpec RKey (RKey × OutKey))
      (StateT (MACScheme.PRFState CKey RKey (RKey × OutKey)) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (MACScheme.PRFState CKey RKey (RKey × OutKey)) ProbComp)
      + MACScheme.prfEval (rootHealPrf rootStep)
  let usedHeal : PcsRootHealState Sc Pt RKey → Bool :=
    fun s => decide (t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B))
  have hTrue : (rootHealPrf rootStep).branch true (pcsToRootPrfRed D K kdf rootStep t_corr A) =ᵈ
      pcsRootHealCustomBranch D K kdf rootStep t_corr
        (fun _ _ => ($ᵗ (RKey × OutKey) : ProbComp (RKey × OutKey))) A := by
    unfold MACScheme.branch pcsToRootPrfRed pcsRootHealCustomBranch
    change (do
        let K_prf ← ($ᵗ CKey : ProbComp CKey)
        (simulateQ prfOuter (do
          let k ← liftProbTo ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
          let rk₀ ← liftProbTo ($ᵗ RKey : ProbComp RKey)
          (simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) A).run'
            { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ })).run'
          { key := K_prf, b := true, table := [] }) =ᵈ _
    have hstep : ∀ K_prf : CKey,
        (simulateQ prfOuter (do
          let k ← liftProbTo ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
          let rk₀ ← liftProbTo ($ᵗ RKey : ProbComp RKey)
          (simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) A).run'
            { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ })).run'
          { key := K_prf, b := true, table := [] } =ᵈ
        (do
          let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
          let rk₀ ← ($ᵗ RKey : ProbComp RKey)
          (simulateQ (pcsRootHealCustomImpl D K kdf rootStep t_corr
              (fun _ _ => ($ᵗ (RKey × OutKey) : ProbComp (RKey × OutKey)))) A).run'
            { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ }) := by
      intro K_prf
      simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, prfOuter, simulateQ_stateT_liftProbTo,
        bind_map_left, map_bind]
      refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun rk₀ => ?_
      change (simulateQ prfOuter ((simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) A).run'
          { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ })).run'
          { key := K_prf, b := true, table := [] } =ᵈ _
      have hflat : (simulateQ prfOuter
          ((simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) A).run'
            { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ })).run'
          { key := K_prf, b := true, table := [] } =
          (simulateQ (prfOuter.mapStateTBase
            (pcsToRootPrfImpl D K kdf rootStep t_corr)).flattenStateT A).run'
            ({ cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ },
             { key := K_prf, b := true, table := [] }) := by
        rw [QueryImpl.simulateQ_mapStateTBase_run']
        exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
      rw [hflat]
      let Inv : PcsRootHealState Sc Pt RKey × MACScheme.PRFState CKey RKey (RKey × OutKey) → Prop :=
        fun p => p.2.b = true ∧
          (max (p.1.cka.epoch .A) (p.1.cka.epoch .B) < t_corr + 2 → p.2.table = [])
      refine evalDistEq_simulateQ_run'_of_map _ _ Inv Prod.fst
        (fun t ⟨s, ps⟩ hI => ?_) (fun t ⟨s, ps⟩ hI => ?_) A ⟨rfl, fun _ => rfl⟩
      · rcases hI with ⟨hb, htab⟩
        dsimp only at hb htab
        rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure,
            simulateQ_query_apply, prfOuter, StateT.run_bind, map_bind, mem_support_bind_iff] at hz
          rcases hz with ⟨w, hw, rfl⟩
          have hw2 := mem_support_liftTarget_ofLift_run hw
          exact ⟨hw2 ▸ hb, fun hlt => hw2 ▸ htab hlt⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            StateT.run_bind, StateT.run_get, pure_bind] at hz
          by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hb, htab⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, map_bind,
              map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, rfl⟩
            refine ⟨hb, fun hlt => htab ?_⟩
            have hle : max (s.cka.epoch .A) (s.cka.epoch .B) ≤
                max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
                  (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) :=
              max_update_ge_of_ge le_rfl (Nat.le_succ _)
            simp only [GameState.afterSend] at hlt; omega
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            StateT.run_bind, StateT.run_get, pure_bind] at hz
          by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hb, htab⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
            rcases hz with rfl
            refine ⟨hb, fun hlt => htab ?_⟩
            have hle := max_update_ge_of_ge (epoch := s.cka.epoch) (P := P)
              (n := s.cka.epoch P + 1) le_rfl (Nat.le_succ _)
            simp only [GameState.afterSend] at hlt; omega
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            StateT.run_bind, StateT.run_get, pure_bind] at hz
          cases hcr : s.cka.canReceive P
          · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hb, htab⟩
          · cases hm : s.cka.lastMsg
            · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
                simulateQ_pure, map_pure, mem_support_pure_iff] at hz
              rcases hz with rfl; exact ⟨hb, htab⟩
            · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
                mem_support_pure_iff] at hz
              rcases hz with rfl
              refine ⟨hb, fun hlt => htab ?_⟩
              rename_i T
              have hmeq := max_afterReceive_eq (γ := ((hybridCkaScheme D K kdf).receive (s.cka.st P) T).1) hcr
              rw [← hmeq]; exact hlt
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            StateT.run_bind, StateT.run_get, pure_bind] at hz
          by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true <;>
            simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, simulateQ_pure,
              map_pure, mem_support_pure_iff] at hz <;>
            rcases hz with rfl <;> exact ⟨hb, htab⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hb, htab⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            StateT.run_bind, StateT.run_get, pure_bind] at hz
          by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hb, htab⟩
          · have hcs : s.cka.canSend P = true := by cases h : s.cka.canSend P <;> simp_all
            have heq : s.cka.epoch P + 1 = t_corr + 2 := by
              have hne : (s.cka.epoch P + 1 != t_corr + 2) = false := by
                cases h : (s.cka.epoch P + 1 != t_corr + 2) <;> simp_all
              simpa [bne_iff_ne] using hne
            have hm := epoch_eq_max_of_canSend hcs
            have htab0 : ps.table = [] := htab (by omega)
            simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left,
              simulateQ_query_apply, QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get,
              hb, htab0, List.lookup_nil, liftM_stateT_run, map_bind, map_pure,
              mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, _, _, rfl⟩
            refine ⟨rfl, fun hlt => ?_⟩
            have hge := max_update_self_ge (epoch := s.cka.epoch) (P := P) (n := s.cka.epoch P + 1)
            simp only [GameState.afterSend] at hlt; omega
      · rcases hI with ⟨hb, htab⟩
        dsimp only at hb htab
        rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind,
            simulateQ_pure, simulateQ_query_apply, prfOuter, StateT.run_bind, map_bind]
          exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_bind, simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo,
              bind_map_left, map_bind, map_pure]
            exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
          cases hcr : s.cka.canReceive P
          · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
          · cases hm : s.cka.lastMsg
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
                simulateQ_pure, map_pure]
              exact EvalDistEq.rfl
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
              exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true <;>
            simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, simulateQ_pure,
              map_pure] <;>
            exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
            simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
          · have hcs : s.cka.canSend P = true := by cases h : s.cka.canSend P <;> simp_all
            have heq : s.cka.epoch P + 1 = t_corr + 2 := by
              have hne : (s.cka.epoch P + 1 != t_corr + 2) = false := by
                cases h : (s.cka.epoch P + 1 != t_corr + 2) <;> simp_all
              simpa [bne_iff_ne] using hne
            have hm := epoch_eq_max_of_canSend hcs
            have htab0 : ps.table = [] := htab (by omega)
            simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_bind, simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo,
              bind_map_left, simulateQ_query_apply, QueryImpl.add_apply_inr, MACScheme.prfEval,
              StateT.run_get, hb, htab0, List.lookup_nil, map_bind, map_pure]
            exact EvalDistEq.rfl
    exact (EvalDistEq.bind_right _ hstep).trans (evalDistEq_bind_const_sample _)
  have hFalse : (rootHealPrf rootStep).branch false (pcsToRootPrfRed D K kdf rootStep t_corr A) =ᵈ
      pcsRootHealCustomBranch D K kdf rootStep t_corr
        (fun rk _ => do let I' ← ($ᵗ CKey : ProbComp CKey); pure (rootStep rk I')) A := by
    unfold MACScheme.branch pcsToRootPrfRed pcsRootHealCustomBranch
    have hstep1 : (do
        let K_prf ← ($ᵗ CKey : ProbComp CKey)
        (simulateQ prfOuter (do
          let k ← liftProbTo ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
          let rk₀ ← liftProbTo ($ᵗ RKey : ProbComp RKey)
          (simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) A).run'
            { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ })).run'
          { key := K_prf, b := false, table := [] }) =ᵈ
      (do
        let K_prf ← ($ᵗ CKey : ProbComp CKey)
        let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
        let rk₀ ← ($ᵗ RKey : ProbComp RKey)
        (simulateQ (pcsRootHealCustomImpl D K kdf rootStep t_corr
            (fun rk _ => pure (rootStep rk K_prf))) A).run'
          { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ }) := by
      refine EvalDistEq.bind_right _ fun K_prf => ?_
      simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, prfOuter, simulateQ_stateT_liftProbTo,
        bind_map_left, map_bind]
      refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun rk₀ => ?_
      change (simulateQ prfOuter ((simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) A).run'
          { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ })).run'
          { key := K_prf, b := false, table := [] } =ᵈ _
      have hflat : (simulateQ prfOuter
          ((simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) A).run'
            { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ })).run'
          { key := K_prf, b := false, table := [] } =
          (simulateQ (prfOuter.mapStateTBase
            (pcsToRootPrfImpl D K kdf rootStep t_corr)).flattenStateT A).run'
            ({ cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ },
             { key := K_prf, b := false, table := [] }) := by
        rw [QueryImpl.simulateQ_mapStateTBase_run']
        exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
      rw [hflat]
      let Inv : PcsRootHealState Sc Pt RKey × MACScheme.PRFState CKey RKey (RKey × OutKey) → Prop :=
        fun p => p.2.key = K_prf ∧ p.2.b = false
      refine evalDistEq_simulateQ_run'_of_map _ _ Inv Prod.fst
        (fun t ⟨s, ps⟩ hI => ?_) (fun t ⟨s, ps⟩ hI => ?_) A ⟨rfl, rfl⟩
      · rcases hI with ⟨hk, hb⟩
        dsimp only at hk hb
        rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure,
            simulateQ_query_apply, prfOuter, StateT.run_bind, map_bind, mem_support_bind_iff] at hz
          rcases hz with ⟨w, hw, rfl⟩
          have hw2 := mem_support_liftTarget_ofLift_run hw
          exact ⟨hw2 ▸ hk, hw2 ▸ hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            StateT.run_bind, StateT.run_get, pure_bind] at hz
          by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hk, hb⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, map_bind,
              map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, rfl⟩; exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            StateT.run_bind, StateT.run_get, pure_bind] at hz
          by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true <;>
            simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz <;>
            rcases hz with rfl <;> exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            StateT.run_bind, StateT.run_get, pure_bind] at hz
          cases hcr : s.cka.canReceive P
          · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hk, hb⟩
          · cases hm : s.cka.lastMsg <;>
              simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
                mem_support_pure_iff] at hz <;>
              rcases hz with rfl <;> exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            StateT.run_bind, StateT.run_get, pure_bind] at hz
          by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true <;>
            simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, simulateQ_pure,
              map_pure, mem_support_pure_iff] at hz <;>
            rcases hz with rfl <;> exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            StateT.run_bind, StateT.run_get, pure_bind] at hz
          by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hk, hb⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left,
              simulateQ_query_apply, QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get,
              hb, map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, rfl⟩; exact ⟨hk, hb⟩
      · rcases hI with ⟨hk, hb⟩
        dsimp only at hk hb
        rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind,
            simulateQ_pure, simulateQ_query_apply, prfOuter, StateT.run_bind, map_bind]
          exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_bind, simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo,
              bind_map_left, map_bind, map_pure]
            exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
          cases hcr : s.cka.canReceive P
          · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
          · cases hm : s.cka.lastMsg
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
                simulateQ_pure, map_pure]
              exact EvalDistEq.rfl
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
              exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true <;>
            simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, simulateQ_pure,
              map_pure] <;>
            exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
            simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
            pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_bind, simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo,
              bind_map_left, simulateQ_query_apply, QueryImpl.add_apply_inr, MACScheme.prfEval,
              StateT.run_get, rootHealPrf, hk, hb, map_bind, map_pure]
            exact EvalDistEq.rfl
    refine hstep1.trans ?_
    refine (evalDistEq_bind_swap ($ᵗ CKey : ProbComp CKey)
        ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)) _).trans ?_
    refine EvalDistEq.bind_right _ fun k => ?_
    refine (evalDistEq_bind_swap ($ᵗ CKey : ProbComp CKey)
        ($ᵗ RKey : ProbComp RKey) _).trans ?_
    refine EvalDistEq.bind_right _ fun rk₀ => ?_
    refine eager_eq_lazy_single_use
      (pcsRootHealCustomImpl D K kdf rootStep t_corr
        (fun rk _ => do let I' ← ($ᵗ CKey : ProbComp CKey); pure (rootStep rk I')))
      (fun K_prf => pcsRootHealCustomImpl D K kdf rootStep t_corr
        (fun rk _ => pure (rootStep rk K_prf)))
      usedHeal
      (fun K_prf t s hu => ?_)
      (fun t s hu => ?_)
      A _ (by simp [usedHeal, CryptoGames.CKA.initState])
    · have hge : t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B) := by
        simpa [usedHeal] using hu
      rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
      · refine ⟨rfl, fun z hz => ?_⟩
        rw [mem_support_liftTarget_ofLift_run hz]; exact hu
      · refine ⟨rfl, fun z hz => ?_⟩
        simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          simpa [usedHeal, GameState.afterSend] using
            max_update_ge_of_ge (P := P) (n := s.cka.epoch P + 1) hge (Nat.le_succ _)
      · refine ⟨rfl, fun z hz => ?_⟩
        simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          rcases hz with rfl
          simpa [usedHeal, GameState.afterSend] using
            max_update_ge_of_ge (P := P) (n := s.cka.epoch P + 1) hge (Nat.le_succ _)
      · refine ⟨rfl, fun z hz => ?_⟩
        simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        cases hcr : s.cka.canReceive P
        · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · cases hm : s.cka.lastMsg
          · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact hu
          · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
            rcases hz with rfl
            simpa [usedHeal, GameState.afterReceive] using
              max_update_ge_of_ge (P := P) (n := s.cka.epoch P + 1) hge (Nat.le_succ _)
      · refine ⟨rfl, fun z hz => ?_⟩
        simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, mem_support_pure_iff] at hz <;>
          rcases hz with rfl <;> exact hu
      · refine ⟨rfl, fun z hz => ?_⟩
        simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, StateT.run_pure,
          pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · have href : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true := by
          cases hcs : s.cka.canSend P
          · simp
          · have hm := epoch_eq_max_of_canSend hcs
            simp only [Bool.not_true, Bool.false_or, bne_iff_ne]; omega
        refine ⟨by simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind,
            href, ↓reduceIte], fun z hz => ?_⟩
        simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, href,
          ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
    · have hlt : max (s.cka.epoch .A) (s.cka.epoch .B) < t_corr + 2 := by
        have : ¬(t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B)) := by
          simpa [usedHeal] using hu
        omega
      rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
      · left; intro _; refine ⟨rfl, fun z hz => ?_⟩
        rw [mem_support_liftTarget_ofLift_run hz]; exact hu
      · left; intro _; refine ⟨rfl, fun z hz => ?_⟩
        simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          have hltS : s.cka.epoch P + 1 < t_corr + 2 := by
            by_contra h; simp [show t_corr + 2 ≤ s.cka.epoch P + 1 by omega] at h1
          have hlt' := max_update_eq_of_le (P := P) (n := s.cka.epoch P + 1) hlt hltS
          simp only [usedHeal, GameState.afterSend, decide_eq_false_iff_not]; omega
      · left; intro _; refine ⟨rfl, fun z hz => ?_⟩
        simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          rcases hz with rfl
          have hle : s.cka.epoch P + 1 ≤ t_corr := by by_contra h; simp [h] at h1
          have hlt' := max_update_eq_of_le (P := P) (n := s.cka.epoch P + 1) hlt (by omega)
          simp only [usedHeal, GameState.afterSend, decide_eq_false_iff_not]; omega
      · left; intro _; refine ⟨rfl, fun z hz => ?_⟩
        simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        cases hcr : s.cka.canReceive P
        · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · cases hm : s.cka.lastMsg
          · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact hu
          · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
            rcases hz with rfl
            rename_i T
            have hmeq := max_afterReceive_eq (γ := ((hybridCkaScheme D K kdf).receive (s.cka.st P) T).1) hcr
            simp only [usedHeal, hmeq, decide_eq_false_iff_not]; omega
      · left; intro _; refine ⟨rfl, fun z hz => ?_⟩
        simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, mem_support_pure_iff] at hz <;>
          rcases hz with rfl <;> exact hu
      · left; intro _; refine ⟨rfl, fun z hz => ?_⟩
        simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, StateT.run_pure,
          pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
        · left; intro K_prf
          refine ⟨by simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind,
              h1, ↓reduceIte], fun z hz => ?_⟩
          simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, h1,
            ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · right
          have heq : s.cka.epoch P + 1 = t_corr + 2 := by
            have hne : (s.cka.epoch P + 1 != t_corr + 2) = false := by
              cases h : (s.cka.epoch P + 1 != t_corr + 2) <;> simp_all
            simpa [bne_iff_ne] using hne
          refine ⟨?_, fun K_prf z hz => ?_⟩
          · simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, h1,
              Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
              bind_assoc]
            exact evalDistEq_bind_swap ($ᵗ CKey : ProbComp CKey)
              ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)) _
          · simp only [pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, h1,
              Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
              bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, rfl⟩
            have hge := max_update_self_ge (epoch := s.cka.epoch) (P := P) (n := s.cka.epoch P + 1)
            simp only [usedHeal, GameState.afterSend, decide_eq_true_eq]; omega
  rw [hTrue.evalDist_eq, hFalse.evalDist_eq]

/-- **Post-Compromise Root-Key Healing Under Broken Classical DH (Main Single-Epoch PCS Theorem):**
Even after full session state corruption at `t_corr` (leaking `rk`, `γ_A`, `γ_B`) and adversarial
coins up to `t_corr`, AND with ALL classical DH scalars exposed at every epoch via `revealDh`,
one honest uncorrupted SPQR ML-KEM-768 epoch (`t_heal = t_corr + 2`) heals `(rk', out')` back to
pseudorandom up to `ε_mlkem_cca + ε_spqr_prf + δ_mlkem + ε_root_prf`. -/
theorem pcsRootHealAdvantage_le_brokenDh (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (rootStep : RKey → CKey → RKey × OutKey)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) [DecidableEq Pt] :
    pcsRootHealAdvantage D K kdf rootStep t_corr A ≤
      mlkemIndCcaAdvantage K
        (redMlKemCca D K kdf (t_corr + 2) (pcsToRevealDhRed rootStep t_corr A)) +
      (spqrKdfPrf kdf).prfAdvantage
        (redSpqrKdfPrf D K kdf (t_corr + 2) (pcsToRevealDhRed rootStep t_corr A)) +
      δ_mlkem +
      (rootHealPrf rootStep).prfAdvantage (pcsToRootPrfRed D K kdf rootStep t_corr A) := by
  rw [pcsRootHealAdvantage_eq_boolDist]
  let G1 := pcsRootHealCustomBranch D K kdf rootStep t_corr
    (fun rk _ => do let I' ← ($ᵗ CKey : ProbComp CKey); pure (rootStep rk I')) A
  have htri := boolDist_triangle
    𝒟[pcsRootHealBranch D K kdf rootStep t_corr true A]
    𝒟[G1]
    𝒟[pcsRootHealBranch D K kdf rootStep t_corr false A]
  have h2 : 𝒟[pcsRootHealBranch D K kdf rootStep t_corr true A].boolDist 𝒟[G1] =
      (rootHealPrf rootStep).prfAdvantage (pcsToRootPrfRed D K kdf rootStep t_corr A) :=
    hop2_rootHealPrf D K kdf rootStep t_corr A
  have h1Eq : 𝒟[G1].boolDist 𝒟[pcsRootHealBranch D K kdf rootStep t_corr false A] =
      revealDhAdvantage D K kdf 1 (t_corr + 2) (pcsToRevealDhRed rootStep t_corr A) := by
    rw [revealDhAdvantage_eq_boolDist,
      (revealDhBranch_pcsToRevealDh_eq D K kdf rootStep t_corr true A).evalDist_eq,
      (revealDhBranch_pcsToRevealDh_eq D K kdf rootStep t_corr false A).evalDist_eq,
      (pcsRootHealBranch_false_eq D K kdf rootStep t_corr A).evalDist_eq]
    rfl
  have h1 : revealDhAdvantage D K kdf 1 (t_corr + 2) (pcsToRevealDhRed rootStep t_corr A) ≤
      mlkemIndCcaAdvantage K
        (redMlKemCca D K kdf (t_corr + 2) (pcsToRevealDhRed rootStep t_corr A)) +
      (spqrKdfPrf kdf).prfAdvantage
        (redSpqrKdfPrf D K kdf (t_corr + 2) (pcsToRevealDhRed rootStep t_corr A)) +
      δ_mlkem :=
    revealDhAdvantage_le_pq D K kdf δ_mlkem hCorr (t_corr + 2) (pcsToRevealDhRed rootStep t_corr A)
  rw [h2, h1Eq] at htri
  calc _ ≤ (rootHealPrf rootStep).prfAdvantage (pcsToRootPrfRed D K kdf rootStep t_corr A) +
            revealDhAdvantage D K kdf 1 (t_corr + 2) (pcsToRevealDhRed rootStep t_corr A) := htri
    _ ≤ (rootHealPrf rootStep).prfAdvantage (pcsToRootPrfRed D K kdf rootStep t_corr A) +
          (mlkemIndCcaAdvantage K
            (redMlKemCca D K kdf (t_corr + 2) (pcsToRevealDhRed rootStep t_corr A)) +
          (spqrKdfPrf kdf).prfAdvantage
            (redSpqrKdfPrf D K kdf (t_corr + 2) (pcsToRevealDhRed rootStep t_corr A)) +
          δ_mlkem) := add_le_add le_rfl h1
    _ = _ := by ac_rfl

/-- Concrete Signal Double-Ratchet `rootKdf` Post-Compromise Healing Corollary under broken DH. -/
theorem pcsRootHealAdvantage_signalRootKdf_le_brokenDh
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (F : ShaState → Bytes → ShaState) (keyToBytes32 : CKey → Bytes)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt (BitVec 256) (BitVec 256)) [DecidableEq Pt] :
    let step : BitVec 256 → CKey → BitVec 256 × BitVec 256 :=
      fun rk ck => CryptoGames.Ratchet.rootKdf F rk (keyToBytes32 ck)
    pcsRootHealAdvantage D K kdf step t_corr A ≤
      mlkemIndCcaAdvantage K
        (redMlKemCca D K kdf (t_corr + 2) (pcsToRevealDhRed step t_corr A)) +
      (spqrKdfPrf kdf).prfAdvantage
        (redSpqrKdfPrf D K kdf (t_corr + 2) (pcsToRevealDhRed step t_corr A)) +
      δ_mlkem +
      (rootHealPrf step).prfAdvantage (pcsToRootPrfRed D K kdf step t_corr A) :=
  pcsRootHealAdvantage_le_brokenDh D K kdf _ δ_mlkem hCorr t_corr A

/-- Concrete Signal SPQR V1 `spqrChainNextRootStep` Post-Compromise Healing Corollary
(using trivial 1-element auxiliary output `Fin 1` so the challenge tests pure 32-byte `nextRoot`
pseudorandomness). -/
theorem pcsRootHealAdvantage_spqrChainNextRootStep_le_brokenDh
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → BitVec 256)
    (F : ShaState → Bytes → ShaState) (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem)
    (t_corr : ℕ) (A : PcsRootHealAdv Sc Pt (BitVec 256) (Fin 1)) [DecidableEq Pt] :
    let step : BitVec 256 → BitVec 256 → BitVec 256 × Fin 1 :=
      fun rk ck => (spqrChainNextRootStep F rk ck, 0)
    pcsRootHealAdvantage D K kdf step t_corr A ≤
      mlkemIndCcaAdvantage K
        (redMlKemCca D K kdf (t_corr + 2) (pcsToRevealDhRed step t_corr A)) +
      (spqrKdfPrf kdf).prfAdvantage
        (redSpqrKdfPrf D K kdf (t_corr + 2) (pcsToRevealDhRed step t_corr A)) +
      δ_mlkem +
      (rootHealPrf step).prfAdvantage (pcsToRootPrfRed D K kdf step t_corr A) :=
  pcsRootHealAdvantage_le_brokenDh D K kdf _ δ_mlkem hCorr t_corr A

end PcsRootHeal

/-! ## 3. Multi-Step `PRFPRNG` Post-Compromise Healing Under Broken Classical DH -/

section PcsPrfPrng

variable {Sc Pt CKey RKey RState OutKey : Type} [Zero Pt] [DecidableEq CKey]
  [SampleableType Sc] [SampleableType CKey] [SampleableType RKey] [SampleableType OutKey]

/-- Fixed-bit branch of ACD19 `PRFPRNG.game`. -/
private def prfPrngBranch (prng : PRFPRNG RKey RState CKey OutKey) (b : Bool)
    (B : PRFPRNG.Adversary RState CKey OutKey) : ProbComp Bool := do
  let kr ← ($ᵗ RKey : ProbComp RKey)
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (PRFPRNG.GameState RState CKey OutKey) ProbComp)
    + PRFPRNG.oracleImpl prng
  (simulateQ impl B).run' { σ := prng.init kr, b }

private theorem prfPrngAdvantage_eq_boolDist (prng : PRFPRNG RKey RState CKey OutKey)
    (B : PRFPRNG.Adversary RState CKey OutKey) :
    PRFPRNG.advantage prng B =
      𝒟[prfPrngBranch prng true B].boolDist 𝒟[prfPrngBranch prng false B] := by
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
  unfold PRFPRNG.advantage PRFPRNG.game prfPrngBranch
  congr 2
  refine bind_congr fun b => ?_
  cases b <;> simp

/-- Straight-line reduction from `PcsPrfPrngAdv` at `t_corr` to `RevealDhSpec` at
`tStar = t_corr + 2` (Hop 1: replaces `I_{t_corr + 2}` with uniform `$ᵗ CKey`). -/
@[expose] def pcsPrngToRevealDhImpl (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ) :
    QueryImpl (unifSpec + PcsPrfPrngSpec Sc Pt RState OutKey)
      (StateT ((Party → ℕ) × RState) (OracleComp (unifSpec + RevealDhSpec Sc Pt CKey)))
  | .inl u =>
    StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey) (.inl u) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) _)
  | .inr (.inl (.inl (.inl (.inl (.inl P))))) => do
    let st : (Party → ℕ) × RState ← get
    if decide (t_corr + 2 ≤ st.1 P + 1) then return none
    let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
      (.inr (.inl (.inl (.inl (.inl (.inl (.inl P))))))) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridMsg Pt × CKey)))
    match res with
    | none => return none
    | some (T, I) =>
      let out := prng.up st.2 I
      set (Function.update st.1 P (st.1 P + 1), out.1)
      return some (T, out.2)
  | .inr (.inl (.inl (.inl (.inl (.inr ⟨P, r⟩))))) => do
    let st : (Party → ℕ) × RState ← get
    let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
      (.inr (.inl (.inl (.inl (.inl (.inl (.inr ⟨P, r⟩))))))) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridMsg Pt × CKey)))
    match res with
    | none => return none
    | some (T, I) =>
      let out := prng.up st.2 I
      set (Function.update st.1 P (st.1 P + 1), out.1)
      return some (T, out.2)
  | .inr (.inl (.inl (.inl (.inr P)))) => do
    let st : (Party → ℕ) × RState ← get
    let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
      (.inr (.inl (.inl (.inl (.inr P))))) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option Unit))
    match res with
    | none => return none
    | some () =>
      set (Function.update st.1 P (st.1 P + 1), st.2)
      return some ()
  | .inr (.inl (.inl (.inr ()))) => do
    let st : (Party → ℕ) × RState ← get
    if decide (max (st.1 .A) (st.1 .B) ≤ t_corr) then
      let stA ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
        (.inr (.inl (.inl (.inr .A)))) :
        OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridState Sc Pt)))
      let stB ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
        (.inr (.inl (.inl (.inr .B)))) :
        OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridState Sc Pt)))
      match stA, stB with
      | some gA, some gB => return some (st.2, gA, gB)
      | _, _ => return none
    else
      return none
  | .inr (.inl (.inr P)) =>
    StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey) (.inr (.inl (.inr P))) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (State Sc Pt))
  | .inr (.inr P) => do
    let st : (Party → ℕ) × RState ← get
    if !decide (t_corr + 2 ≤ st.1 P + 1) then return none
    if st.1 P + 1 == t_corr + 2 then
      let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
        (.inr (.inl (.inl (.inl (.inl (.inr P)))))) :
        OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridMsg Pt × CKey)))
      match res with
      | none => return none
      | some (T, I) =>
        let out := prng.up st.2 I
        set (Function.update st.1 P (st.1 P + 1), out.1)
        return some (T, out.2)
    else
      let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
        (.inr (.inl (.inl (.inl (.inl (.inl (.inl P))))))) :
        OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridMsg Pt × CKey)))
      match res with
      | none => return none
      | some (T, I) =>
        let out := prng.up st.2 I
        set (Function.update st.1 P (st.1 P + 1), out.1)
        return some (T, out.2)

/-- Broken-DH CKA adversary extracted from `PcsPrfPrngAdv` for Hop 1 (`tStar = t_corr + 2`). -/
@[expose] def pcsPrngToRevealDhRed (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) : RevealDhAdversary Sc Pt CKey :=
  (do
    let kr ← liftProbTo (S := RevealDhSpec Sc Pt CKey) ($ᵗ RKey : ProbComp RKey)
    (simulateQ (pcsPrngToRevealDhImpl (Sc := Sc) (Pt := Pt) prng t_corr) A).run'
      (fun _ => 0, prng.init kr) :
    OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) Bool)

omit [Zero Pt] [DecidableEq CKey] [SampleableType Sc] [SampleableType CKey] [SampleableType OutKey] in
/-- `pcsPrngToRevealDhRed` issues zero `probeDecaps` queries. -/
theorem pcsPrngToRevealDhRed_zero_probe_queries (prng : PRFPRNG RKey RState CKey OutKey)
    (t_corr : ℕ) (A : PcsPrfPrngAdv Sc Pt RState OutKey) :
    OracleComp.IsQueryBoundP
      (pcsPrngToRevealDhRed (Sc := Sc) (Pt := Pt) prng t_corr A)
      (isProbeQuery (Sc := Sc) (Pt := Pt) (CKey := CKey)) 0 := by
  unfold pcsPrngToRevealDhRed
  have hmain : ∀ {α : Type} (oa : OracleComp (unifSpec + PcsPrfPrngSpec Sc Pt RState OutKey) α)
      (st : (Party → ℕ) × RState),
      OracleComp.IsQueryBoundP
        ((simulateQ (pcsPrngToRevealDhImpl (Sc := Sc) (Pt := Pt) prng t_corr) oa).run st)
        (isProbeQuery (Sc := Sc) (Pt := Pt) (CKey := CKey)) 0 := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro st; simp
    | query_bind t k ih =>
      intro st
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        liftM_self, StateT.run_bind]
      rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
      · simp only [pcsPrngToRevealDhImpl, StateT.run_lift, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind]
        exact ⟨Or.inl (by simp [isProbeQuery]), fun _ => by simp [isProbeQuery]; exact ih _ _⟩
      · simp only [pcsPrngToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : decide (t_corr + 2 ≤ st.1 P + 1) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none st
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          rw [isQueryBoundP_query_bind]
          refine ⟨Or.inl (by simp [isProbeQuery]), fun res => ?_⟩
          simp only [isProbeQuery, ↓reduceIte]
          cases res with
          | none => simp only [StateT.run_pure, pure_bind]; exact ih none st
          | some p => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; exact ih _ _
      · simp only [pcsPrngToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
          bind_assoc]
        rw [isQueryBoundP_query_bind]
        refine ⟨Or.inl (by simp [isProbeQuery]), fun res => ?_⟩
        simp only [isProbeQuery, ↓reduceIte]
        cases res with
        | none => simp only [StateT.run_pure, pure_bind]; exact ih none st
        | some p => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; exact ih _ _
      · simp only [pcsPrngToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
          bind_assoc]
        rw [isQueryBoundP_query_bind]
        refine ⟨Or.inl (by simp [isProbeQuery]), fun res => ?_⟩
        simp only [isProbeQuery, ↓reduceIte]
        cases res with
        | none => simp only [StateT.run_pure, pure_bind]; exact ih none st
        | some u => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; exact ih _ _
      · simp only [pcsPrngToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : decide (max (st.1 .A) (st.1 .B) ≤ t_corr) = true
        · simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          rw [isQueryBoundP_query_bind]
          refine ⟨Or.inl (by simp [isProbeQuery]), fun stA => ?_⟩
          simp only [isProbeQuery, ↓reduceIte]
          rw [isQueryBoundP_query_bind]
          refine ⟨Or.inl (by simp [isProbeQuery]), fun stB => ?_⟩
          simp only [isProbeQuery, ↓reduceIte]
          cases stA <;> cases stB <;> simp only [StateT.run_pure, pure_bind] <;> exact ih _ _
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none st
      · simp only [pcsPrngToRevealDhImpl, StateT.run_lift, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind]
        exact ⟨Or.inl (by simp [isProbeQuery]), fun _ => by simp [isProbeQuery]; exact ih _ _⟩
      · simp only [pcsPrngToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!decide (t_corr + 2 ≤ st.1 P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none st
        · by_cases heq : (st.1 P + 1 == t_corr + 2) = true
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
            rw [isQueryBoundP_query_bind]
            refine ⟨Or.inl (by simp [isProbeQuery]), fun res => ?_⟩
            simp only [isProbeQuery, ↓reduceIte]
            cases res with
            | none => simp only [StateT.run_pure, pure_bind]; exact ih none st
            | some p => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; exact ih _ _
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
            rw [isQueryBoundP_query_bind]
            refine ⟨Or.inl (by simp [isProbeQuery]), fun res => ?_⟩
            simp only [isProbeQuery, ↓reduceIte]
            cases res with
            | none => simp only [StateT.run_pure, pure_bind]; exact ih none st
            | some p => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; exact ih _ _
  refine (OracleComp.isQueryBoundP_bind (m := 0) (n := 0)
    (isQueryBoundP_liftProbTo_pred (fun _ => by simp [isProbeQuery]) _ 0)
    (fun kr _ => ?_)).mono (by omega)
  change OracleComp.IsQueryBoundP (Prod.fst <$>
    (simulateQ (pcsPrngToRevealDhImpl (Sc := Sc) (Pt := Pt) prng t_corr) A).run
      (fun _ => 0, prng.init kr)) _ 0
  rw [map_eq_bind_pure_comp]
  exact (OracleComp.isQueryBoundP_bind (m := 0) (n := 0) (hmain A (fun _ => 0, prng.init kr))
    (fun _ _ => by simp)).mono (by omega)

/-- Straight-line reduction from `PcsPrfPrngAdv` at `t_corr` to ACD19 `PRFPRNG.spec` (Hop 2):
routes pre-heal steps through `process`, `corruptSess` through `corr`, epoch `t_corr + 2` through
`challPrng none` (healing `PRFPRNG`'s `corr` flag with a fresh uniform input), and all subsequent
epochs `t > t_corr + 2` through `challPrng (some I_t)`. -/
@[expose] def pcsPrngToPrngImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (t_corr : ℕ) :
    QueryImpl (unifSpec + PcsPrfPrngSpec Sc Pt RState OutKey)
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + PRFPRNG.spec RState CKey OutKey)))
  | .inl u =>
    StateT.lift (query (spec := unifSpec + PRFPRNG.spec RState CKey OutKey) (.inl u) :
      OracleComp (unifSpec + PRFPRNG.spec RState CKey OutKey) _)
  | .inr (.inl (.inl (.inl (.inl (.inl P))))) => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if !(s.canSend P) || decide (t_corr + 2 ≤ s.epoch P + 1) then return none
    let r ← StateT.lift (liftProbTo (S := PRFPRNG.spec RState CKey OutKey)
      ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)))
    let out := (hybridCkaScheme D K kdf).send (s.st P) r
    let res ← StateT.lift (query (spec := unifSpec + PRFPRNG.spec RState CKey OutKey)
      (.inr (.inl (.inl (.inl (some out.2.2))))) :
      OracleComp (unifSpec + PRFPRNG.spec RState CKey OutKey) (Option OutKey))
    match res with
    | none => return none
    | some ok =>
      set (s.afterSend P out.1 out.2.1)
      return some (out.2.1, ok)
  | .inr (.inl (.inl (.inl (.inl (.inr ⟨P, r⟩))))) => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if !(s.canSend P) || !decide (s.epoch P + 1 ≤ t_corr) then return none
    let out := (hybridCkaScheme D K kdf).send (s.st P) r
    let res ← StateT.lift (query (spec := unifSpec + PRFPRNG.spec RState CKey OutKey)
      (.inr (.inl (.inl (.inl (some out.2.2))))) :
      OracleComp (unifSpec + PRFPRNG.spec RState CKey OutKey) (Option OutKey))
    match res with
    | none => return none
    | some ok =>
      set (s.afterSend P out.1 out.2.1)
      return some (out.2.1, ok)
  | .inr (.inl (.inl (.inl (.inr P)))) => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if !(s.canReceive P) then return none
    match s.lastMsg with
    | none => return none
    | some T =>
      let recvSt := ((hybridCkaScheme D K kdf).receive (s.st P) T).1
      set (s.afterReceive P recvSt)
      return some ()
  | .inr (.inl (.inl (.inr ()))) => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if decide (max (s.epoch .A) (s.epoch .B) ≤ t_corr) then
      let res ← StateT.lift (query (spec := unifSpec + PRFPRNG.spec RState CKey OutKey)
        (.inr (.inr ())) :
        OracleComp (unifSpec + PRFPRNG.spec RState CKey OutKey) (Option RState))
      match res with
      | none => return none
      | some σ => return some (σ, s.st .A, s.st .B)
    else return none
  | .inr (.inl (.inr P)) => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    return (s.st P).1
  | .inr (.inr P) => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if !(s.canSend P) || !decide (t_corr + 2 ≤ s.epoch P + 1) then return none
    let r ← StateT.lift (liftProbTo (S := PRFPRNG.spec RState CKey OutKey)
      ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)))
    let out := (hybridCkaScheme D K kdf).send (s.st P) r
    let inp : Option CKey := if s.epoch P + 1 == t_corr + 2 then none else some out.2.2
    let res ← StateT.lift (query (spec := unifSpec + PRFPRNG.spec RState CKey OutKey)
      (.inr (.inl (.inl (.inr inp)))) :
      OracleComp (unifSpec + PRFPRNG.spec RState CKey OutKey) (Option OutKey))
    match res with
    | none => return none
    | some ok =>
      set (s.afterSend P out.1 out.2.1)
      return some (out.2.1, ok)

/-- ACD19 `PRFPRNG` adversary extracted from `PcsPrfPrngAdv` for Hop 2. -/
@[expose] def pcsPrngToPrngRed (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (t_corr : ℕ) (A : PcsPrfPrngAdv Sc Pt RState OutKey) :
    PRFPRNG.Adversary RState CKey OutKey :=
  (do
    let k ← liftProbTo (S := PRFPRNG.spec RState CKey OutKey)
      ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
    (simulateQ (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr) A).run'
      (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false) :
    OracleComp (unifSpec + PRFPRNG.spec RState CKey OutKey) Bool)

/-- Intermediate game `H_1` for `PcsPrfPrng`: real outputs at all epochs, with `I_{t_corr + 2}`
replaced by a fresh uniform `$ᵗ CKey` (and all other epochs real). -/
private def pcsPrngMidImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ) (bHeal : Bool) :
    QueryImpl (unifSpec + PcsPrfPrngSpec Sc Pt RState OutKey)
      (StateT (PcsPrfPrngState Sc Pt RState) ProbComp)
  | .inl u =>
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) u
  | .inr (.inl (.inl (.inl (.inl (.inl P))))) => do
    let s ← get
    if !(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1) then return none
    let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let out := (hybridCkaScheme D K kdf).send (s.cka.st P) r
    let res := prng.up s.σ out.2.2
    set ({ cka := s.cka.afterSend P out.1 out.2.1, σ := res.1 } : PcsPrfPrngState Sc Pt RState)
    return some (out.2.1, res.2)
  | .inr (.inl (.inl (.inl (.inl (.inr ⟨P, r⟩))))) => do
    let s ← get
    if !(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr) then return none
    let out := (hybridCkaScheme D K kdf).send (s.cka.st P) r
    let res := prng.up s.σ out.2.2
    set ({ cka := s.cka.afterSend P out.1 out.2.1, σ := res.1 } : PcsPrfPrngState Sc Pt RState)
    return some (out.2.1, res.2)
  | .inr (.inl (.inl (.inl (.inr P)))) => do
    let s ← get
    if !(s.cka.canReceive P) then return none
    match s.cka.lastMsg with
    | none => return none
    | some T =>
      let recvSt := ((hybridCkaScheme D K kdf).receive (s.cka.st P) T).1
      set ({ s with cka := s.cka.afterReceive P recvSt } : PcsPrfPrngState Sc Pt RState)
      return some ()
  | .inr (.inl (.inl (.inr ()))) => do
    let s ← get
    if decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) then
      return some (s.σ, s.cka.st .A, s.cka.st .B)
    else return none
  | .inr (.inl (.inr P)) => do
    let s ← get
    return (s.cka.st P).1
  | .inr (.inr P) => do
    let s ← get
    if !(s.cka.canSend P) || !decide (t_corr + 2 ≤ s.cka.epoch P + 1) then return none
    let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let out := (hybridCkaScheme D K kdf).send (s.cka.st P) r
    if bHeal && (s.cka.epoch P + 1 == t_corr + 2) then
      let I' ← liftM ($ᵗ CKey : ProbComp CKey)
      let res := prng.up s.σ I'
      set ({ cka := s.cka.afterSend P out.1 out.2.1, σ := res.1 } : PcsPrfPrngState Sc Pt RState)
      return some (out.2.1, res.2)
    else
      let res := prng.up s.σ out.2.2
      set ({ cka := s.cka.afterSend P out.1 out.2.1, σ := res.1 } : PcsPrfPrngState Sc Pt RState)
      return some (out.2.1, res.2)

private def pcsPrngMidBranch (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ) (bHeal : Bool)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) : ProbComp Bool := do
  let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
  let kr ← ($ᵗ RKey : ProbComp RKey)
  (simulateQ (pcsPrngMidImpl D K kdf prng t_corr bHeal) A).run'
    { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, σ := prng.init kr }

/-- Erased-`σ` oracle for the `b = true` branch of `pcsPrfPrngHealGame`: once
`t_corr + 2 ≤ max epoch`, `σ` is never read again, so `Option RState` erases to `none`. -/
private def pcsPrngErasedImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ) :
    QueryImpl (unifSpec + PcsPrfPrngSpec Sc Pt RState OutKey)
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Option RState) ProbComp)
  | .inl u =>
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Option RState) ProbComp) u
  | .inr (.inl (.inl (.inl (.inl (.inl P))))) => do
    let s ← get
    if !(s.1.canSend P) || decide (t_corr + 2 ≤ s.1.epoch P + 1) then return none
    match s.2 with
    | none => return none
    | some σ =>
      let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
      let out := (hybridCkaScheme D K kdf).send (s.1.st P) r
      let res := prng.up σ out.2.2
      set (s.1.afterSend P out.1 out.2.1, some res.1)
      return some (out.2.1, res.2)
  | .inr (.inl (.inl (.inl (.inl (.inr ⟨P, r⟩))))) => do
    let s ← get
    if !(s.1.canSend P) || !decide (s.1.epoch P + 1 ≤ t_corr) then return none
    match s.2 with
    | none => return none
    | some σ =>
      let out := (hybridCkaScheme D K kdf).send (s.1.st P) r
      let res := prng.up σ out.2.2
      set (s.1.afterSend P out.1 out.2.1, some res.1)
      return some (out.2.1, res.2)
  | .inr (.inl (.inl (.inl (.inr P)))) => do
    let s ← get
    if !(s.1.canReceive P) then return none
    match s.1.lastMsg with
    | none => return none
    | some T =>
      let recvSt := ((hybridCkaScheme D K kdf).receive (s.1.st P) T).1
      set (s.1.afterReceive P recvSt, s.2)
      return some ()
  | .inr (.inl (.inl (.inr ()))) => do
    let s ← get
    if decide (max (s.1.epoch .A) (s.1.epoch .B) ≤ t_corr) then
      match s.2 with
      | none => return none
      | some σ => return some (σ, s.1.st .A, s.1.st .B)
    else return none
  | .inr (.inl (.inr P)) => do
    let s ← get
    return (s.1.st P).1
  | .inr (.inr P) => do
    let s ← get
    if !(s.1.canSend P) || !decide (t_corr + 2 ≤ s.1.epoch P + 1) then return none
    let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let out := (hybridCkaScheme D K kdf).send (s.1.st P) r
    let ok' ← liftM ($ᵗ OutKey : ProbComp OutKey)
    set (s.1.afterSend P out.1 out.2.1, (none : Option RState))
    return some (out.2.1, ok')

omit [DecidableEq CKey] [SampleableType OutKey] in
/-- Hop 1 equivalence: `revealDhBranch ... b (pcsPrngToRevealDhRed ...)` equals
`pcsPrngMidBranch ... b`. -/
private theorem revealDhBranch_pcsPrngToRevealDh_eq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ) (b : Bool)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) :
    revealDhBranch D K kdf 1 (t_corr + 2) b (pcsPrngToRevealDhRed prng t_corr A) =ᵈ
      pcsPrngMidBranch D K kdf prng t_corr b A := by
  unfold revealDhBranch pcsPrngToRevealDhRed pcsPrngMidBranch
  refine EvalDistEq.bind_right _ fun k => ?_
  let outer : QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey)
      (StateT (RevealDhState Sc Pt) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RevealDhState Sc Pt) ProbComp)
      + revealDhOracleImpl D K kdf 1 (t_corr + 2)
  change (simulateQ outer (liftProbTo ($ᵗ RKey : ProbComp RKey) >>= fun kr =>
      (simulateQ (pcsPrngToRevealDhImpl prng t_corr) A).run' (fun _ => 0, prng.init kr))).run'
      { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b } =ᵈ _
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, outer, simulateQ_stateT_liftProbTo,
    bind_map_left, map_bind]
  refine EvalDistEq.bind_right _ fun kr => ?_
  change (simulateQ outer ((simulateQ (pcsPrngToRevealDhImpl prng t_corr) A).run'
      (fun _ => 0, prng.init kr))).run'
      { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b } =ᵈ _
  have hflat : (simulateQ outer
      ((simulateQ (pcsPrngToRevealDhImpl (Sc := Sc) (Pt := Pt) prng t_corr) A).run'
        (fun _ => 0, prng.init kr))).run'
      { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b } =
      (simulateQ (outer.mapStateTBase
        (pcsPrngToRevealDhImpl (Sc := Sc) (Pt := Pt) prng t_corr)).flattenStateT A).run'
        ((fun _ => 0, prng.init kr),
         { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b }) := by
    rw [QueryImpl.simulateQ_mapStateTBase_run']
    exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
  rw [hflat]
  let Inv : ((Party → ℕ) × RState) × RevealDhState Sc Pt → Prop :=
    fun p => p.1.1 = p.2.base.epoch ∧ p.2.base.b = b
  let φ : ((Party → ℕ) × RState) × RevealDhState Sc Pt → PcsPrfPrngState Sc Pt RState :=
    fun p => { cka := { p.2.base with b := false }, σ := p.1.2 }
  refine evalDistEq_simulateQ_run'_of_map _ _ Inv φ
    (fun t ⟨⟨ep, σ⟩, s⟩ hI => ?_) (fun t ⟨⟨ep, σ⟩, s⟩ hI => ?_) A ⟨rfl, rfl⟩
  · rcases hI with ⟨hep, hb⟩
    dsimp only at hep hb
    rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, StateT.run_bind, map_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨w, hw, rfl⟩
      have hw2 := mem_support_liftTarget_ofLift_run hw
      exact ⟨hw2 ▸ hep, hw2 ▸ hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : decide (t_corr + 2 ≤ ep P + 1) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · have hne : (s.base.epoch P + 1 == t_corr + 2) = false := by
          simp only [beq_eq_false_iff_ne]; rw [← hep]; simp at h1; omega
        simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
          simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
          StateT.run_get, pure_bind, hne, Bool.or_false] at hz
        cases hcs : s.base.canSend P
        · simp only [hcs, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
            map_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hep, hb⟩
        · simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
            simulateQ_pure, map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          exact ⟨by simp [GameState.afterSend, hep], hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind,
        simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
        CryptoGames.CKA.sendWithAdversaryCoinsImpl] at hz
      by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ t_corr + 2)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
        rcases hz with rfl
        exact ⟨by simp [GameState.afterSend, hep], hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind,
        simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
        CryptoGames.CKA.receiveImpl] at hz
      cases hcr : s.base.canReceive P
      · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
          map_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · cases hm : s.base.lastMsg
        · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
            simulateQ_pure, map_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hep, hb⟩
        · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
          rcases hz with rfl
          exact ⟨by simp [GameState.afterReceive, hep], hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : decide (max (ep .A) (ep .B) ≤ t_corr) = true
      · have hall : s.base.allowCorr (t_corr + 2) = true := by
          simp only [GameState.allowCorr, ← hep, decide_eq_true_eq] at h1 ⊢; omega
        simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
          simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl, StateT.run_get,
          hall, Bool.true_or, StateT.run_pure, pure_bind, map_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl,
        revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
        map_pure, mem_support_pure_iff] at hz
      rcases hz with rfl; exact ⟨hep, hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!decide (t_corr + 2 ≤ ep P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · by_cases heq : (ep P + 1 == t_corr + 2) = true
        · have heq' : (s.base.epoch P + 1 != t_corr + 2) = false := by
            rw [← hep]; simp only [bne_eq_false_iff_eq]; simpa using heq
          simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, StateT.run_bind, StateT.run_lift,
            simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, revealDhOracleImpl, revealDhChallImpl, StateT.run_get,
            pure_bind, heq', Bool.or_false] at hz
          cases hcs : s.base.canSend P
          · simp only [hcs, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
              map_pure, mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hep, hb⟩
          · cases hb' : s.base.b <;>
              simp only [hcs, hb', Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
                simulateQ_pure, map_bind, map_pure, mem_support_bind_iff,
                mem_support_pure_iff] at hz
            · rcases hz with ⟨_, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
            · rcases hz with ⟨_, _, _, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
        · have hne : (s.base.epoch P + 1 == t_corr + 2) = false := by
            rw [← hep]; exact Bool.eq_false_iff.mpr heq
          simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, StateT.run_bind, StateT.run_lift,
            simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
            StateT.run_get, pure_bind, hne, Bool.or_false] at hz
          cases hcs : s.base.canSend P
          · simp only [hcs, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
              map_pure, mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hep, hb⟩
          · simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_pure, map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
  · rcases hI with ⟨hep, hb⟩
    dsimp only at hep hb
    rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        pcsPrngMidImpl, QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, StateT.run_bind, map_bind]
      exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hcsEq : ({ s.base with b := false }.canSend P) = s.base.canSend P := rfl
      have hepEq : ({ s.base with b := false }.epoch P) = ep P := by simp [hep]
      rw [hcsEq, hepEq]
      by_cases h1 : decide (t_corr + 2 ≤ ep P + 1) = true
      · simp only [h1, ↓reduceIte, Bool.or_true, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · have hne : (s.base.epoch P + 1 == t_corr + 2) = false := by
          simp only [beq_eq_false_iff_ne]; rw [← hep]; simp at h1; omega
        simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.or_false, StateT.run_bind,
          StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
          QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
          CryptoGames.CKA.sendImpl, StateT.run_get, pure_bind, hne]
        cases hcs : s.base.canSend P
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
            map_pure]
          exact EvalDistEq.rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
            simulateQ_pure, map_bind, map_pure, GameState.afterSend]
          exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
        simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
        CryptoGames.CKA.sendWithAdversaryCoinsImpl]
      have hcsEq : ({ s.base with b := false }.canSend P) = s.base.canSend P := rfl
      have hleEq : decide ({ s.base with b := false }.epoch P + 1 ≤ t_corr) =
          decide (s.base.epoch P + 1 + 2 ≤ t_corr + 2) := by
        simp
      rw [hcsEq, hleEq]
      by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ t_corr + 2)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, simulateQ_pure, map_pure, GameState.afterSend]
        exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
        simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
        CryptoGames.CKA.receiveImpl]
      have hcrEq : ({ s.base with b := false }.canReceive P) = s.base.canReceive P := rfl
      have hmEq : ({ s.base with b := false }.lastMsg) = s.base.lastMsg := rfl
      rw [hcrEq, hmEq]
      cases hcr : s.base.canReceive P
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · cases hm : s.base.lastMsg
        · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
            simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
        · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, simulateQ_pure, map_pure, GameState.afterReceive]
          exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hepA : ({ s.base with b := false }.epoch .A) = ep .A := by simp [hep]
      have hepB : ({ s.base with b := false }.epoch .B) = ep .B := by simp [hep]
      rw [hepA, hepB]
      by_cases h1 : decide (max (ep .A) (ep .B) ≤ t_corr) = true
      · have hall : s.base.allowCorr (t_corr + 2) = true := by
          simp only [GameState.allowCorr, ← hep, decide_eq_true_eq] at h1 ⊢; omega
        simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
          simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl, StateT.run_get,
          hall, Bool.true_or, StateT.run_pure, pure_bind, map_pure]
        exact EvalDistEq.rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        pcsPrngMidImpl, StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
        outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl,
        revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]
      exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hcsEq : ({ s.base with b := false }.canSend P) = s.base.canSend P := rfl
      have hepEq : ({ s.base with b := false }.epoch P) = ep P := by simp [hep]
      rw [hcsEq, hepEq]
      by_cases h1 : (!decide (t_corr + 2 ≤ ep P + 1)) = true
      · simp only [h1, ↓reduceIte, Bool.or_true, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · by_cases heq : (ep P + 1 == t_corr + 2) = true
        · have heq' : (s.base.epoch P + 1 != t_corr + 2) = false := by
            rw [← hep]; simp only [bne_eq_false_iff_eq]; simpa using heq
          simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, Bool.or_false, StateT.run_bind,
            StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl,
            revealDhChallImpl, StateT.run_get, pure_bind, heq']
          cases hcs : s.base.canSend P
          · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
              map_pure]
            exact EvalDistEq.rfl
          · cases b
            · simp only [hb, Bool.not_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte,
                StateT.run_bind, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind,
                bind_assoc, simulateQ_pure, map_bind, map_pure, GameState.afterSend]
              exact EvalDistEq.rfl
            · simp only [hb, Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
                StateT.run_bind, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind,
                bind_assoc, simulateQ_pure, map_bind, map_pure, GameState.afterSend]
              exact EvalDistEq.rfl
        · have hne : (s.base.epoch P + 1 == t_corr + 2) = false := by
            rw [← hep]; exact Bool.eq_false_iff.mpr heq
          have heqF : (ep P + 1 == t_corr + 2) = false := Bool.eq_false_iff.mpr heq
          simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, Bool.or_false, Bool.and_false,
            StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
            outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl,
            liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_get, pure_bind, hne]
          cases hcs : s.base.canSend P
          · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
              map_pure]
            exact EvalDistEq.rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_pure, map_bind, map_pure, GameState.afterSend]
            exact EvalDistEq.rfl

omit [DecidableEq CKey] in
/-- `pcsPrfPrngHealBranch ... false` equals `pcsPrngMidBranch ... false`. -/
private theorem pcsPrfPrngHealBranch_false_eq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) :
    pcsPrfPrngHealBranch D K kdf prng t_corr false A =ᵈ
      pcsPrngMidBranch D K kdf prng t_corr false A := by
  unfold pcsPrfPrngHealBranch pcsPrngMidBranch
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun kr => ?_
  refine evalDistEq_simulateQ_run'_of_map _ _ (fun s => s.cka.b = false) id
    (fun t s hb => ?_) (fun t s hb => ?_) A rfl
  · rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · intro z hz; rw [mem_support_liftTarget_ofLift_run hz]; exact hb
    · intro z hz
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; simpa [GameState.afterSend] using hb
    · intro z hz
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl; simpa [GameState.afterSend] using hb
    · intro z hz
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hcr : s.cka.canReceive P
      · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · cases hm : s.cka.lastMsg
        · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hb
        · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          rcases hz with rfl; simpa [GameState.afterReceive] using hb
    · intro z hz
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, mem_support_pure_iff] at hz <;>
        rcases hz with rfl <;> exact hb
    · intro z hz
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
      rcases hz with rfl; exact hb
    · intro z hz
      simp only [QueryImpl.add_apply_inr, pcsPrfPrngOracleImpl, StateT.run_bind, StateT.run_get,
        pure_bind] at hz
      by_cases h1 : (!(s.cka.canSend P) || !decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · simp only [h1, hb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; simpa [GameState.afterSend] using hb
  · rw [map_snd_id]; simp only [id_eq]
    rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · simp only [QueryImpl.add_apply_inl, pcsPrngMidImpl]; exact EvalDistEq.rfl
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.add_apply_inr, pcsPrfPrngOracleImpl, pcsPrngMidImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      by_cases h1 : (!(s.cka.canSend P) || !decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte]; exact EvalDistEq.rfl
      · simp only [h1, hb, Bool.false_eq_true, Bool.false_and, ↓reduceIte, StateT.run_bind,
          liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
        exact EvalDistEq.rfl

/-- Hop 2a (`b = false`): `prfPrngBranch prng false (pcsPrngToPrngRed ...)` equals
`pcsPrngMidBranch ... true`. -/
private theorem prfPrngBranch_false_eq_mid (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) :
    prfPrngBranch prng false (pcsPrngToPrngRed D K kdf t_corr A) =ᵈ
      pcsPrngMidBranch D K kdf prng t_corr true A := by
  unfold prfPrngBranch pcsPrngToPrngRed pcsPrngMidBranch
  let outer : QueryImpl (unifSpec + PRFPRNG.spec RState CKey OutKey)
      (StateT (PRFPRNG.GameState RState CKey OutKey) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (PRFPRNG.GameState RState CKey OutKey) ProbComp)
      + PRFPRNG.oracleImpl prng
  have hswap : (do
      let kr ← ($ᵗ RKey : ProbComp RKey)
      (simulateQ outer (liftProbTo ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)) >>= fun k =>
        (simulateQ (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false))).run'
        { σ := prng.init kr, b := false }) =ᵈ
    (do
      let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
      let kr ← ($ᵗ RKey : ProbComp RKey)
      (simulateQ (outer.mapStateTBase
          (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr)).flattenStateT
        A).run' (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false,
          { σ := prng.init kr, b := false })) := by
    have h1 : (do
        let kr ← ($ᵗ RKey : ProbComp RKey)
        (simulateQ outer (liftProbTo ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)) >>= fun k =>
          (simulateQ (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr) A).run'
            (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false))).run'
          { σ := prng.init kr, b := false }) =
      (do
        let kr ← ($ᵗ RKey : ProbComp RKey)
        let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
        (simulateQ (outer.mapStateTBase
            (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr)).flattenStateT
          A).run' (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false,
            { σ := prng.init kr, b := false })) := by
      refine bind_congr fun kr => ?_
      simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, outer, simulateQ_stateT_liftProbTo,
        bind_map_left, map_bind]
      refine bind_congr fun k => ?_
      change (simulateQ outer
        ((simulateQ (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false))).run'
        { σ := prng.init kr, b := false } = _
      rw [QueryImpl.simulateQ_mapStateTBase_run']
      exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
    rw [h1]
    exact evalDistEq_bind_swap ($ᵗ RKey : ProbComp RKey)
      ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)) _
  refine hswap.trans ?_
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun kr => ?_
  let Inv : GameState (HybridState Sc Pt) (HybridMsg Pt) ×
      PRFPRNG.GameState RState CKey OutKey → Prop :=
    fun p => p.2.b = false ∧ p.2.prf = false ∧
      (t_corr + 2 ≤ max (p.1.epoch .A) (p.1.epoch .B) → p.2.corr = false)
  let φ : GameState (HybridState Sc Pt) (HybridMsg Pt) ×
      PRFPRNG.GameState RState CKey OutKey → PcsPrfPrngState Sc Pt RState :=
    fun p => { cka := p.1, σ := p.2.σ }
  refine evalDistEq_simulateQ_run'_of_map _ _ Inv φ
    (fun t ⟨s, ps⟩ hI => ?_) (fun t ⟨s, ps⟩ hI => ?_) A
    ⟨rfl, rfl, fun h => by simp [CryptoGames.CKA.initState] at h⟩
  · rcases hI with ⟨hb, hprf, hcorr⟩
    dsimp only at hb hprf hcorr
    rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, StateT.run_bind, map_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨w, hw, rfl⟩
      have hw2 := mem_support_liftTarget_ofLift_run hw
      exact ⟨hw2 ▸ hb, hw2 ▸ hprf, fun h => hw2 ▸ hcorr h⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.canSend P) || decide (t_corr + 2 ≤ s.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
      · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
        have hltS : s.epoch P + 1 < t_corr + 2 := by
          by_contra h; simp [show t_corr + 2 ≤ s.epoch P + 1 by omega] at h1
        have hm := epoch_eq_max_of_canSend hcs
        have hlt1 : max (Function.update s.epoch P (s.epoch P + 1) .A)
            (Function.update s.epoch P (s.epoch P + 1) .B) < t_corr + 2 :=
          max_update_eq_of_le (by omega) hltS
        simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
          outer, simulateQ_stateT_liftProbTo, bind_map_left, simulateQ_query_apply,
          QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, PRFPRNG.oracleImpl,
          PRFPRNG.processImpl, StateT.run_get, hprf, PRFPRNG.samIfNec, liftM_stateT_run, map_bind,
          map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩
        exact ⟨hb, rfl, fun hge => by dsimp only [GameState.afterSend] at hge; omega⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 ≤ t_corr)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
      · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
        have hle : s.epoch P + 1 ≤ t_corr := by by_contra h; simp [h] at h1
        have hm := epoch_eq_max_of_canSend hcs
        have hlt1 : max (Function.update s.epoch P (s.epoch P + 1) .A)
            (Function.update s.epoch P (s.epoch P + 1) .B) < t_corr + 2 :=
          max_update_eq_of_le (by omega) (by omega)
        simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
          simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          PRFPRNG.oracleImpl, PRFPRNG.processImpl, StateT.run_get, hprf, PRFPRNG.samIfNec,
          liftM_stateT_run, map_pure, mem_support_pure_iff] at hz
        rcases hz with rfl
        exact ⟨hb, rfl, fun hge => by dsimp only [GameState.afterSend] at hge; omega⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hcr : s.canReceive P
      · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
      · cases hm : s.lastMsg
        · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            simulateQ_pure, map_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
        · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
          rcases hz with rfl
          rename_i T
          have hmeq := max_afterReceive_eq (γ := ((hybridCkaScheme D K kdf).receive (s.st P) T).1) hcr
          exact ⟨hb, hprf, fun hge => hcorr (hmeq ▸ hge)⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : decide (max (s.epoch .A) (s.epoch .B) ≤ t_corr) = true
      · simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
          pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
          QueryImpl.add_apply_inr, PRFPRNG.oracleImpl, PRFPRNG.corrImpl, StateT.run_get, hprf,
          Bool.false_eq_true, map_pure, mem_support_pure_iff] at hz
        rcases hz with rfl
        have hlt : max (s.epoch .A) (s.epoch .B) < t_corr + 2 := by
          simp only [decide_eq_true_eq] at h1; omega
        exact ⟨hb, rfl, fun hge => by dsimp only at hge; omega⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.canSend P) || !decide (t_corr + 2 ≤ s.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
      · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
        have hgeS : t_corr + 2 ≤ s.epoch P + 1 := by by_contra h; simp [h] at h1
        have hm := epoch_eq_max_of_canSend hcs
        by_cases heq : (s.epoch P + 1 == t_corr + 2) = true
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, StateT.run_bind, StateT.run_lift,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            outer, simulateQ_stateT_liftProbTo, bind_map_left, simulateQ_query_apply,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, PRFPRNG.oracleImpl,
            PRFPRNG.challPrngImpl, StateT.run_get, PRFPRNG.samIfNec, liftM_stateT_run,
            Bool.not_true, Bool.and_false, hprf, Bool.false_or, hb, map_bind, map_pure,
            mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, _, _, rfl⟩
          exact ⟨rfl, rfl, fun _ => rfl⟩
        · have hge0 : t_corr + 2 ≤ max (s.epoch .A) (s.epoch .B) := by
            have hne : s.epoch P + 1 ≠ t_corr + 2 := by intro h; simp [h] at heq
            omega
          have hcf : ps.corr = false := hcorr hge0
          simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, StateT.run_bind, StateT.run_lift,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            outer, simulateQ_stateT_liftProbTo, bind_map_left, simulateQ_query_apply,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, PRFPRNG.oracleImpl,
            PRFPRNG.challPrngImpl, StateT.run_get, PRFPRNG.samIfNec, liftM_stateT_run, hcf,
            Bool.false_and, hprf, Bool.false_or, hb, map_bind, map_pure, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          exact ⟨rfl, rfl, fun _ => rfl⟩
  · rcases hI with ⟨hb, hprf, hcorr⟩
    dsimp only at hb hprf hcorr
    rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        pcsPrngMidImpl, QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, StateT.run_bind, map_bind]
      exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases h1 : (!(s.canSend P) || decide (t_corr + 2 ≤ s.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
          liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
          simulateQ_pure, outer, simulateQ_stateT_liftProbTo, bind_map_left, simulateQ_query_apply,
          QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, PRFPRNG.oracleImpl,
          PRFPRNG.processImpl, StateT.run_get, hprf, PRFPRNG.samIfNec, map_bind, map_pure]
        exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 ≤ t_corr)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
          liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
          simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, PRFPRNG.oracleImpl, PRFPRNG.processImpl, StateT.run_get, hprf,
          PRFPRNG.samIfNec, map_pure]
        exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind]
      cases hcr : s.canReceive P
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · cases hm : s.lastMsg
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases h1 : decide (max (s.epoch .A) (s.epoch .B) ≤ t_corr) = true
      · simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
          pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
          QueryImpl.add_apply_inr, PRFPRNG.oracleImpl, PRFPRNG.corrImpl, StateT.run_get, hprf,
          Bool.false_eq_true, map_pure]
        exact EvalDistEq.rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, simulateQ_pure,
        map_pure]
      exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases h1 : (!(s.canSend P) || !decide (t_corr + 2 ≤ s.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
        have hgeS : t_corr + 2 ≤ s.epoch P + 1 := by by_contra h; simp [h] at h1
        have hm := epoch_eq_max_of_canSend hcs
        by_cases heq : (s.epoch P + 1 == t_corr + 2) = true
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, Bool.true_and, StateT.run_bind,
            StateT.run_lift, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind,
            bind_assoc, simulateQ_bind, simulateQ_pure, outer, simulateQ_stateT_liftProbTo,
            bind_map_left, simulateQ_query_apply, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            PRFPRNG.oracleImpl, PRFPRNG.challPrngImpl, StateT.run_get, PRFPRNG.samIfNec,
            Bool.not_true, Bool.and_false, hprf, Bool.false_or, hb, map_bind, map_pure]
          exact EvalDistEq.rfl
        · have hge0 : t_corr + 2 ≤ max (s.epoch .A) (s.epoch .B) := by
            have hne : s.epoch P + 1 ≠ t_corr + 2 := by intro h; simp [h] at heq
            omega
          have hcf : ps.corr = false := hcorr hge0
          have heqF : (s.epoch P + 1 == t_corr + 2) = false := Bool.eq_false_iff.mpr heq
          simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, Bool.true_and, StateT.run_bind,
            StateT.run_lift, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind,
            bind_assoc, simulateQ_bind, simulateQ_pure, outer, simulateQ_stateT_liftProbTo,
            bind_map_left, simulateQ_query_apply, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            PRFPRNG.oracleImpl, PRFPRNG.challPrngImpl, StateT.run_get, PRFPRNG.samIfNec, hcf,
            Bool.false_and, hprf, Bool.false_or, hb, map_bind, map_pure]
          exact EvalDistEq.rfl

/-- Hop 2b (`b = true`): `prfPrngBranch prng true (pcsPrngToPrngRed ...)` equals
`pcsPrfPrngHealBranch ... true` (both reduce to `pcsPrngErasedImpl`). -/
private theorem prfPrngBranch_true_eq_heal (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) :
    prfPrngBranch prng true (pcsPrngToPrngRed D K kdf t_corr A) =ᵈ
      pcsPrfPrngHealBranch D K kdf prng t_corr true A := by
  unfold prfPrngBranch pcsPrngToPrngRed pcsPrfPrngHealBranch
  let outer : QueryImpl (unifSpec + PRFPRNG.spec RState CKey OutKey)
      (StateT (PRFPRNG.GameState RState CKey OutKey) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (PRFPRNG.GameState RState CKey OutKey) ProbComp)
      + PRFPRNG.oracleImpl prng
  have hswap : (do
      let kr ← ($ᵗ RKey : ProbComp RKey)
      (simulateQ outer (liftProbTo ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)) >>= fun k =>
        (simulateQ (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false))).run'
        { σ := prng.init kr, b := true }) =ᵈ
    (do
      let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
      let kr ← ($ᵗ RKey : ProbComp RKey)
      (simulateQ (outer.mapStateTBase
          (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr)).flattenStateT
        A).run' (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false,
          { σ := prng.init kr, b := true })) := by
    have h1 : (do
        let kr ← ($ᵗ RKey : ProbComp RKey)
        (simulateQ outer (liftProbTo ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)) >>= fun k =>
          (simulateQ (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr) A).run'
            (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false))).run'
          { σ := prng.init kr, b := true }) =
      (do
        let kr ← ($ᵗ RKey : ProbComp RKey)
        let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
        (simulateQ (outer.mapStateTBase
            (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr)).flattenStateT
          A).run' (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false,
            { σ := prng.init kr, b := true })) := by
      refine bind_congr fun kr => ?_
      simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, outer, simulateQ_stateT_liftProbTo,
        bind_map_left, map_bind]
      refine bind_congr fun k => ?_
      change (simulateQ outer
        ((simulateQ (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false))).run'
        { σ := prng.init kr, b := true } = _
      rw [QueryImpl.simulateQ_mapStateTBase_run']
      exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
    rw [h1]
    exact evalDistEq_bind_swap ($ᵗ RKey : ProbComp RKey)
      ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)) _
  refine hswap.trans ?_
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun kr => ?_
  let φL : GameState (HybridState Sc Pt) (HybridMsg Pt) ×
      PRFPRNG.GameState RState CKey OutKey →
      GameState (HybridState Sc Pt) (HybridMsg Pt) × Option RState :=
    fun p => (p.1, if max (p.1.epoch .A) (p.1.epoch .B) < t_corr + 2 then some p.2.σ else none)
  let InvL : GameState (HybridState Sc Pt) (HybridMsg Pt) ×
      PRFPRNG.GameState RState CKey OutKey → Prop :=
    fun p => p.2.b = true ∧ p.2.prf = false ∧
      (t_corr + 2 ≤ max (p.1.epoch .A) (p.1.epoch .B) → p.2.corr = false)
  have hL : (simulateQ (outer.mapStateTBase
        (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr)).flattenStateT
      A).run' (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false,
        { σ := prng.init kr, b := true }) =ᵈ
      (simulateQ (pcsPrngErasedImpl D K kdf prng t_corr) A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, some (prng.init kr)) := by
    have hinit : φL (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false,
        { σ := prng.init kr, b := true }) =
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, some (prng.init kr)) := by
      simp [φL, CryptoGames.CKA.initState]
    rw [← hinit]
    refine evalDistEq_simulateQ_run'_of_map _ _ InvL φL
      (fun t ⟨s, ps⟩ hI => ?_) (fun t ⟨s, ps⟩ hI => ?_) A
      ⟨rfl, rfl, fun h => by simp [CryptoGames.CKA.initState] at h⟩
    · rcases hI with ⟨hb, hprf, hcorr⟩
      dsimp only at hb hprf hcorr
      rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
      · intro z hz
        simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure,
          simulateQ_query_apply, outer, StateT.run_bind, map_bind, mem_support_bind_iff] at hz
        rcases hz with ⟨w, hw, rfl⟩
        have hw2 := mem_support_liftTarget_ofLift_run hw
        exact ⟨hw2 ▸ hb, hw2 ▸ hprf, fun h => hw2 ▸ hcorr h⟩
      · intro z hz
        simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.canSend P) || decide (t_corr + 2 ≤ s.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
        · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
          have hltS : s.epoch P + 1 < t_corr + 2 := by
            by_contra h; simp [show t_corr + 2 ≤ s.epoch P + 1 by omega] at h1
          have hm := epoch_eq_max_of_canSend hcs
          have hlt1 : max (Function.update s.epoch P (s.epoch P + 1) .A)
              (Function.update s.epoch P (s.epoch P + 1) .B) < t_corr + 2 :=
            max_update_eq_of_le (by omega) hltS
          simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            outer, simulateQ_stateT_liftProbTo, bind_map_left, simulateQ_query_apply,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, PRFPRNG.oracleImpl,
            PRFPRNG.processImpl, StateT.run_get, hprf, PRFPRNG.samIfNec, liftM_stateT_run,
            map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          exact ⟨hb, rfl, fun hge => by dsimp only [GameState.afterSend] at hge; omega⟩
      · intro z hz
        simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 ≤ t_corr)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
        · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
          have hle : s.epoch P + 1 ≤ t_corr := by by_contra h; simp [h] at h1
          have hm := epoch_eq_max_of_canSend hcs
          have hlt1 : max (Function.update s.epoch P (s.epoch P + 1) .A)
              (Function.update s.epoch P (s.epoch P + 1) .B) < t_corr + 2 :=
            max_update_eq_of_le (by omega) (by omega)
          simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            PRFPRNG.oracleImpl, PRFPRNG.processImpl, StateT.run_get, hprf, PRFPRNG.samIfNec,
            liftM_stateT_run, map_pure, mem_support_pure_iff] at hz
          rcases hz with rfl
          exact ⟨hb, rfl, fun hge => by dsimp only [GameState.afterSend] at hge; omega⟩
      · intro z hz
        simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        cases hcr : s.canReceive P
        · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
        · cases hm : s.lastMsg
          · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
              simulateQ_pure, map_pure, mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
          · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl
            rename_i T
            have hmeq := max_afterReceive_eq (γ := ((hybridCkaScheme D K kdf).receive (s.st P) T).1) hcr
            exact ⟨hb, hprf, fun hge => hcorr (hmeq ▸ hge)⟩
      · intro z hz
        simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : decide (max (s.epoch .A) (s.epoch .B) ≤ t_corr) = true
        · simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set,
            StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            simulateQ_query_apply, outer, QueryImpl.add_apply_inr, PRFPRNG.oracleImpl,
            PRFPRNG.corrImpl, StateT.run_get, hprf, Bool.false_eq_true, map_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl
          have hlt : max (s.epoch .A) (s.epoch .B) < t_corr + 2 := by
            simp only [decide_eq_true_eq] at h1; omega
          exact ⟨hb, rfl, fun hge => by dsimp only at hge; omega⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
      · intro z hz
        simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
      · intro z hz
        simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.canSend P) || !decide (t_corr + 2 ≤ s.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hb, hprf, hcorr⟩
        · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
          have hgeS : t_corr + 2 ≤ s.epoch P + 1 := by by_contra h; simp [h] at h1
          have hm := epoch_eq_max_of_canSend hcs
          by_cases heq : (s.epoch P + 1 == t_corr + 2) = true
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, StateT.run_bind, StateT.run_lift,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, outer, simulateQ_stateT_liftProbTo, bind_map_left,
              simulateQ_query_apply, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              PRFPRNG.oracleImpl, PRFPRNG.challPrngImpl, StateT.run_get, PRFPRNG.samIfNec,
              liftM_stateT_run, Bool.not_true, Bool.and_false, hprf, Bool.false_or, hb, map_bind,
              map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, _, _, _, _, rfl⟩
            exact ⟨rfl, rfl, fun _ => rfl⟩
          · have hge0 : t_corr + 2 ≤ max (s.epoch .A) (s.epoch .B) := by
              have hne : s.epoch P + 1 ≠ t_corr + 2 := by intro h; simp [h] at heq
              omega
            have hcf : ps.corr = false := hcorr hge0
            simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, StateT.run_bind, StateT.run_lift,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, outer, simulateQ_stateT_liftProbTo, bind_map_left,
              simulateQ_query_apply, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              PRFPRNG.oracleImpl, PRFPRNG.challPrngImpl, StateT.run_get, PRFPRNG.samIfNec,
              liftM_stateT_run, hcf, Bool.false_and, hprf, Bool.false_or, hb, map_bind, map_pure,
              mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, _, _, rfl⟩
            exact ⟨rfl, rfl, fun _ => rfl⟩
    · rcases hI with ⟨hb, hprf, hcorr⟩
      dsimp only at hb hprf hcorr
      rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
      · simp only [φL, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          pcsPrngErasedImpl, QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind,
          simulateQ_pure, simulateQ_query_apply, outer, StateT.run_bind, map_bind]
        exact EvalDistEq.rfl
      · simp only [φL, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          pcsPrngErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.canSend P) || decide (t_corr + 2 ≤ s.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
        · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
          have hltS : s.epoch P + 1 < t_corr + 2 := by
            by_contra h; simp [show t_corr + 2 ≤ s.epoch P + 1 by omega] at h1
          have hm := epoch_eq_max_of_canSend hcs
          have hlt0 : max (s.epoch .A) (s.epoch .B) < t_corr + 2 := by omega
          have hlt1 : max (Function.update s.epoch P (s.epoch P + 1) .A)
              (Function.update s.epoch P (s.epoch P + 1) .B) < t_corr + 2 :=
            max_update_eq_of_le hlt0 hltS
          simp only [h1, Bool.false_eq_true, ↓reduceIte, hlt0, StateT.run_bind, StateT.run_lift,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
            simulateQ_bind, simulateQ_pure, outer, simulateQ_stateT_liftProbTo, bind_map_left,
            simulateQ_query_apply, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            PRFPRNG.oracleImpl, PRFPRNG.processImpl, StateT.run_get, hprf, PRFPRNG.samIfNec,
            map_bind, map_pure, GameState.afterSend, hlt1]
          exact EvalDistEq.rfl
      · simp only [φL, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          pcsPrngErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 ≤ t_corr)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
        · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
          have hle : s.epoch P + 1 ≤ t_corr := by by_contra h; simp [h] at h1
          have hm := epoch_eq_max_of_canSend hcs
          have hlt0 : max (s.epoch .A) (s.epoch .B) < t_corr + 2 := by omega
          have hlt1 : max (Function.update s.epoch P (s.epoch P + 1) .A)
              (Function.update s.epoch P (s.epoch P + 1) .B) < t_corr + 2 :=
            max_update_eq_of_le hlt0 (by omega)
          simp only [h1, Bool.false_eq_true, ↓reduceIte, hlt0, StateT.run_bind, StateT.run_lift,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
            simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, PRFPRNG.oracleImpl, PRFPRNG.processImpl, StateT.run_get, hprf,
            PRFPRNG.samIfNec, map_pure, GameState.afterSend, hlt1]
          exact EvalDistEq.rfl
      · simp only [φL, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          pcsPrngErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        cases hcr : s.canReceive P
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
        · cases hm : s.lastMsg
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
              simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
          · rename_i T
            have hmeq := max_afterReceive_eq (γ := ((hybridCkaScheme D K kdf).receive (s.st P) T).1) hcr
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure, hmeq]
            exact EvalDistEq.rfl
      · simp only [φL, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          pcsPrngErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : decide (max (s.epoch .A) (s.epoch .B) ≤ t_corr) = true
        · have hlt0 : max (s.epoch .A) (s.epoch .B) < t_corr + 2 := by
            simp only [decide_eq_true_eq] at h1; omega
          simp only [h1, ↓reduceIte, hlt0, StateT.run_bind, StateT.run_lift, StateT.run_set,
            StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            simulateQ_query_apply, outer, QueryImpl.add_apply_inr, PRFPRNG.oracleImpl,
            PRFPRNG.corrImpl, StateT.run_get, hprf, Bool.false_eq_true, map_pure]
          exact EvalDistEq.rfl
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
      · simp only [φL, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          pcsPrngErasedImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
          simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · simp only [φL, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl,
          pcsPrngErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.canSend P) || !decide (t_corr + 2 ≤ s.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
        · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
          have hgeS : t_corr + 2 ≤ s.epoch P + 1 := by by_contra h; simp [h] at h1
          have hm := epoch_eq_max_of_canSend hcs
          have hnotLt : ¬(max (Function.update s.epoch P (s.epoch P + 1) .A)
              (Function.update s.epoch P (s.epoch P + 1) .B) < t_corr + 2) := by
            have hge := max_update_self_ge (epoch := s.epoch) (P := P) (n := s.epoch P + 1)
            omega
          by_cases heq : (s.epoch P + 1 == t_corr + 2) = true
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, StateT.run_bind, StateT.run_lift,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_bind, simulateQ_pure, outer, simulateQ_stateT_liftProbTo, bind_map_left,
              simulateQ_query_apply, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              PRFPRNG.oracleImpl, PRFPRNG.challPrngImpl, StateT.run_get, PRFPRNG.samIfNec,
              Bool.not_true, Bool.and_false, hprf, Bool.false_or, hb, map_bind, map_pure,
              GameState.afterSend, hnotLt]
            refine EvalDistEq.bind_right _ fun r => ?_
            exact evalDistEq_bind_const_sample _
          · have hge0 : t_corr + 2 ≤ max (s.epoch .A) (s.epoch .B) := by
              have hne : s.epoch P + 1 ≠ t_corr + 2 := by intro h; simp [h] at heq
              omega
            have hcf : ps.corr = false := hcorr hge0
            simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, StateT.run_bind, StateT.run_lift,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_bind, simulateQ_pure, outer, simulateQ_stateT_liftProbTo, bind_map_left,
              simulateQ_query_apply, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              PRFPRNG.oracleImpl, PRFPRNG.challPrngImpl, StateT.run_get, PRFPRNG.samIfNec, hcf,
              Bool.false_and, hprf, Bool.false_or, hb, map_bind, map_pure, GameState.afterSend,
              hnotLt]
            exact EvalDistEq.rfl
  let φR : PcsPrfPrngState Sc Pt RState →
      GameState (HybridState Sc Pt) (HybridMsg Pt) × Option RState :=
    fun s => ({ s.cka with b := false },
      if max (s.cka.epoch .A) (s.cka.epoch .B) < t_corr + 2 then some s.σ else none)
  have hR : (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) +
        pcsPrfPrngOracleImpl D K kdf prng t_corr) A).run'
      { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k true, σ := prng.init kr } =ᵈ
      (simulateQ (pcsPrngErasedImpl D K kdf prng t_corr) A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, some (prng.init kr)) := by
    have hinit : φR { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k true, σ := prng.init kr } =
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, some (prng.init kr)) := by
      simp [φR, CryptoGames.CKA.initState]
    rw [← hinit]
    refine evalDistEq_simulateQ_run'_of_map _ _ (fun s => s.cka.b = true) φR
      (fun t s hb => ?_) (fun t s hb => ?_) A rfl
    · rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
      · intro z hz; rw [mem_support_liftTarget_ofLift_run hz]; exact hb
      · intro z hz
        simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hb
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; simpa [GameState.afterSend] using hb
      · intro z hz
        simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hb
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          rcases hz with rfl; simpa [GameState.afterSend] using hb
      · intro z hz
        simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        cases hcr : s.cka.canReceive P
        · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hb
        · cases hm : s.cka.lastMsg
          · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact hb
          · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
            rcases hz with rfl; simpa [GameState.afterReceive] using hb
      · intro z hz
        simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, mem_support_pure_iff] at hz <;>
          rcases hz with rfl <;> exact hb
      · intro z hz
        simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
          StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · intro z hz
        simp only [QueryImpl.add_apply_inr, pcsPrfPrngOracleImpl, StateT.run_bind, StateT.run_get,
          pure_bind] at hz
        by_cases h1 : (!(s.cka.canSend P) || !decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hb
        · simp only [h1, hb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, _, _, rfl⟩; simpa [GameState.afterSend] using hb
    · rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
      · simp only [φR, QueryImpl.add_apply_inl, pcsPrngErasedImpl]
        exact EvalDistEq.rfl
      · simp only [φR, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
          pcsPrngErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        have hcsEq : ({ s.cka with b := false }.canSend P) = s.cka.canSend P := rfl
        have hepEq : ({ s.cka with b := false }.epoch P) = s.cka.epoch P := rfl
        rw [hcsEq, hepEq]
        by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
        · have hcs : s.cka.canSend P = true := by cases h : s.cka.canSend P <;> simp_all
          have hltS : s.cka.epoch P + 1 < t_corr + 2 := by
            by_contra h; simp [show t_corr + 2 ≤ s.cka.epoch P + 1 by omega] at h1
          have hm := epoch_eq_max_of_canSend hcs
          have hlt0 : max (s.cka.epoch .A) (s.cka.epoch .B) < t_corr + 2 := by omega
          have hlt1 : max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
              (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) < t_corr + 2 :=
            max_update_eq_of_le hlt0 hltS
          simp only [h1, Bool.false_eq_true, ↓reduceIte, hlt0, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_bind, map_pure,
            GameState.afterSend, hlt1]
          exact EvalDistEq.rfl
      · simp only [φR, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
          pcsPrngErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        have hcsEq : ({ s.cka with b := false }.canSend P) = s.cka.canSend P := rfl
        have hepEq : ({ s.cka with b := false }.epoch P) = s.cka.epoch P := rfl
        rw [hcsEq, hepEq]
        by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
        · have hcs : s.cka.canSend P = true := by cases h : s.cka.canSend P <;> simp_all
          have hle : s.cka.epoch P + 1 ≤ t_corr := by by_contra h; simp [h] at h1
          have hm := epoch_eq_max_of_canSend hcs
          have hlt0 : max (s.cka.epoch .A) (s.cka.epoch .B) < t_corr + 2 := by omega
          have hlt1 : max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
              (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) < t_corr + 2 :=
            max_update_eq_of_le hlt0 (by omega)
          simp only [h1, Bool.false_eq_true, ↓reduceIte, hlt0, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, map_pure, GameState.afterSend, hlt1]
          exact EvalDistEq.rfl
      · simp only [φR, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
          pcsPrngErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        have hcrEq : ({ s.cka with b := false }.canReceive P) = s.cka.canReceive P := rfl
        have hmEq : ({ s.cka with b := false }.lastMsg) = s.cka.lastMsg := rfl
        rw [hcrEq, hmEq]
        cases hcr : s.cka.canReceive P
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
        · cases hm : s.cka.lastMsg
          · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
            exact EvalDistEq.rfl
          · rename_i T
            have hmeq : max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
                (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) =
                max (s.cka.epoch .A) (s.cka.epoch .B) :=
              max_afterReceive_eq (γ := ((hybridCkaScheme D K kdf).receive (s.cka.st P) T).1) hcr
            simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_set, StateT.run_pure, pure_bind, map_pure, hmeq, GameState.afterReceive]
            exact EvalDistEq.rfl
      · simp only [φR, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
          pcsPrngErasedImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) = true
        · have hlt0 : max (s.cka.epoch .A) (s.cka.epoch .B) < t_corr + 2 := by
            simp only [decide_eq_true_eq] at h1; omega
          simp only [h1, ↓reduceIte, hlt0, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
          exact EvalDistEq.rfl
      · simp only [φR, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl,
          pcsPrngErasedImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]
        exact EvalDistEq.rfl
      · simp only [φR, QueryImpl.add_apply_inr, pcsPrfPrngOracleImpl, pcsPrngErasedImpl,
          StateT.run_bind, StateT.run_get, pure_bind]
        have hcsEq : ({ s.cka with b := false }.canSend P) = s.cka.canSend P := rfl
        have hepEq : ({ s.cka with b := false }.epoch P) = s.cka.epoch P := rfl
        rw [hcsEq, hepEq]
        by_cases h1 : (!(s.cka.canSend P) || !decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, map_pure]; exact EvalDistEq.rfl
        · have hgeS : t_corr + 2 ≤ s.cka.epoch P + 1 := by by_contra h; simp [h] at h1
          have hnotLt : ¬(max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
              (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B) < t_corr + 2) := by
            have hge := max_update_self_ge (epoch := s.cka.epoch) (P := P) (n := s.cka.epoch P + 1)
            omega
          simp only [h1, hb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_bind, map_pure,
            GameState.afterSend, hnotLt]
          exact EvalDistEq.rfl
  exact hL.trans hR.symm

/-- **Multi-Step `PRFPRNG` Post-Compromise Healing Theorem Under Broken Classical DH:**
After total session corruption at `t_corr` (leaking `σ`, `γ_A`, `γ_B`) with ALL classical DH
scalars unconditionally exposed via `revealDh` at every epoch, once a single honest uncorrupted
SPQR ML-KEM-768 epoch completes (`t_corr + 2`), ALL post-heal `PRFPRNG` outputs (`t ≥ t_corr + 2`)
are simultaneously indistinguishable from uniform up to
`ε_mlkem_cca + ε_spqr_prf + δ_mlkem + Adv^{PRF-PRNG}_prng`. -/
theorem pcsPrfPrngHealAdvantage_le_brokenDh (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (prng : PRFPRNG RKey RState CKey OutKey)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (t_corr : ℕ)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) [DecidableEq Pt] :
    pcsPrfPrngHealAdvantage D K kdf prng t_corr A ≤
      mlkemIndCcaAdvantage K
        (redMlKemCca D K kdf (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A)) +
      (spqrKdfPrf kdf).prfAdvantage
        (redSpqrKdfPrf D K kdf (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A)) +
      δ_mlkem +
      PRFPRNG.advantage prng (pcsPrngToPrngRed D K kdf t_corr A) := by
  rw [pcsPrfPrngHealAdvantage_eq_boolDist]
  have htri := boolDist_triangle
    𝒟[pcsPrfPrngHealBranch D K kdf prng t_corr true A]
    𝒟[pcsPrngMidBranch D K kdf prng t_corr true A]
    𝒟[pcsPrfPrngHealBranch D K kdf prng t_corr false A]
  have h2 : 𝒟[pcsPrfPrngHealBranch D K kdf prng t_corr true A].boolDist
      𝒟[pcsPrngMidBranch D K kdf prng t_corr true A] =
      PRFPRNG.advantage prng (pcsPrngToPrngRed D K kdf t_corr A) := by
    rw [prfPrngAdvantage_eq_boolDist,
      (prfPrngBranch_true_eq_heal D K kdf prng t_corr A).evalDist_eq,
      (prfPrngBranch_false_eq_mid D K kdf prng t_corr A).evalDist_eq]
  have h1Eq : 𝒟[pcsPrngMidBranch D K kdf prng t_corr true A].boolDist
      𝒟[pcsPrfPrngHealBranch D K kdf prng t_corr false A] =
      revealDhAdvantage D K kdf 1 (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A) := by
    rw [revealDhAdvantage_eq_boolDist,
      (revealDhBranch_pcsPrngToRevealDh_eq D K kdf prng t_corr true A).evalDist_eq,
      (revealDhBranch_pcsPrngToRevealDh_eq D K kdf prng t_corr false A).evalDist_eq,
      (pcsPrfPrngHealBranch_false_eq D K kdf prng t_corr A).evalDist_eq]
  have h1 := revealDhAdvantage_le_pq D K kdf δ_mlkem hCorr (t_corr + 2)
    (pcsPrngToRevealDhRed prng t_corr A)
  rw [h2, h1Eq] at htri
  calc _ ≤ PRFPRNG.advantage prng (pcsPrngToPrngRed D K kdf t_corr A) +
            revealDhAdvantage D K kdf 1 (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A) := htri
    _ ≤ PRFPRNG.advantage prng (pcsPrngToPrngRed D K kdf t_corr A) +
          (mlkemIndCcaAdvantage K
            (redMlKemCca D K kdf (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A)) +
          (spqrKdfPrf kdf).prfAdvantage
            (redSpqrKdfPrf D K kdf (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A)) +
          δ_mlkem) := add_le_add le_rfl h1
    _ = _ := by ac_rfl

/-- Concrete Signal `hybridRootPRNG` Multi-Step Post-Compromise Healing Corollary under broken DH. -/
theorem pcsPrfPrngHealAdvantage_hybridRootPRNG_le_brokenDh
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → BitVec 256)
    (F : ShaState → Bytes → ShaState)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (t_corr : ℕ)
    (A : PcsPrfPrngAdv Sc Pt (BitVec 256) (BitVec 256)) [DecidableEq Pt] :
    pcsPrfPrngHealAdvantage D K kdf (hybridRootPRNG F) t_corr A ≤
      mlkemIndCcaAdvantage K
        (redMlKemCca D K kdf (t_corr + 2)
          (pcsPrngToRevealDhRed (hybridRootPRNG F) t_corr A)) +
      (spqrKdfPrf kdf).prfAdvantage
        (redSpqrKdfPrf D K kdf (t_corr + 2)
          (pcsPrngToRevealDhRed (hybridRootPRNG F) t_corr A)) +
      δ_mlkem +
      PRFPRNG.advantage (hybridRootPRNG F) (pcsPrngToPrngRed D K kdf t_corr A) :=
  pcsPrfPrngHealAdvantage_le_brokenDh D K kdf (hybridRootPRNG F) δ_mlkem hCorr t_corr A

end PcsPrfPrng

/-! ## 4. Receiver-Side Root-Key Healing Agreement -/

section ReceiverAgreement

variable {Sc Pt CKey RKey OutKey : Type} [Zero Pt] [DecidableEq RKey] [DecidableEq OutKey]
  [DecidableEq CKey] [SampleableType Sc]

/-- **Receiver-Side Healed Root-Key Agreement:** over an honest post-compromise healing epoch
(fresh coins `(x₀, seed₀)` at `t_corr + 1` and `(x₁, (seed₁, m₁))` at `t_corr + 2`), the
receiver's decapsulated root step `rootStep rk I_recv` agrees with the sender's healed root step
`rootStep rk I_send` except with probability at most `δ_mlkem`. -/
theorem pcsReceiverRootKeyAgrees_prob_le_delta (D : DHFun Sc Pt) (hD : D.Commutes) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (rootStep : RKey → CKey → RKey × OutKey)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (rk : RKey) :
    let cka := hybridCkaScheme D K kdf
    𝒟[do
        let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
        let r ← ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
        let sendOut := cka.send (cka.initA k) r
        let recvOut := cka.receive (cka.initB k) sendOut.2.1
        pure (decide (rootStep rk sendOut.2.2 ≠ rootStep rk recvOut.2))] {true} ≤ δ_mlkem := by
  refine le_trans ?_ (hybridCka_epoch_disagree_prob_le_delta D hD K kdf δ_mlkem hCorr)
  refine Computational.Proofs.Hndl.Spqr.SingleUseBase.evalDist_bind_true_mono _ _ _ fun k =>
    Computational.Proofs.Hndl.Spqr.SingleUseBase.evalDist_bind_true_mono _ _ _ fun r => ?_
  by_cases heq : (hybridCkaScheme D K kdf).send ((hybridCkaScheme D K kdf).initA k) r |>.2.2 =
      ((hybridCkaScheme D K kdf).receive ((hybridCkaScheme D K kdf).initB k)
        (((hybridCkaScheme D K kdf).send ((hybridCkaScheme D K kdf).initA k) r).2.1)).2
  · simp [heq]
  · simp only [heq, ne_eq, decide_not]
    cases decide (rootStep rk ((hybridCkaScheme D K kdf).send ((hybridCkaScheme D K kdf).initA k) r).2.2 =
        rootStep rk ((hybridCkaScheme D K kdf).receive ((hybridCkaScheme D K kdf).initB k)
          (((hybridCkaScheme D K kdf).send ((hybridCkaScheme D K kdf).initA k) r).2.1)).2) <;> simp

end ReceiverAgreement

end Computational.Proofs.Hndl.Spqr.PcsHealing
