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

Proves single-epoch root-key PCS healing (`pcsRootHealAdvantage_le_brokenDh`), multi-step
`PRFPRNG` PCS healing (`pcsPrfPrngHealAdvantage_le_brokenDh`), concrete Signal root-KDF and
SPQR V1 chain corollaries, and receiver-side root-key agreement
(`pcsReceiverRootKeyAgrees_prob_le_delta`).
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
  (boolDist_triangle evalDistEq_simulateQ_run'_of_rel evalDistEq_simulateQ_run'_of_map
   eager_eq_lazy_single_use hybridCka_epoch_agrees hybridCka_epoch_disagree_prob_le_delta
   simulateQ_simulateQ simulateQ_query_apply
   liftM_self map_snd_id liftM_stateT_run liftTarget_ofLift_run mem_support_liftTarget_ofLift_run
   liftCkaImpl_run evalDistEq_bind_swap evalDistEq_bind_const_sample
   isQueryBoundP_query_bind isQueryBoundP_simulateQ_run_zero simulateQ_run'_flatten
   epoch_eq_max_of_canSend epoch_other_le_max max_update_eq_of_le max_update_ge_of_ge
   max_update_self_ge max_afterSend_le_succ max_afterReceive_eq)
open Computational.Proofs.Hndl.Spqr.BrokenDhPqReduction
  (liftProbTo redMlKemCca redSpqrKdfPrf prfAdvantage_eq_boolDist revealDhAdvantage_le_pq
   redMlKemCca_decaps_query_bound simulateQ_stateT_liftProbTo isQueryBoundP_liftProbTo_pred)

/-! ## 1. Single-Epoch Post-Compromise Root-Key Healing Under Broken Classical DH -/

section PcsRootHeal

variable {Sc Pt CKey RKey OutKey : Type} [Zero Pt] [DecidableEq RKey]
  [SampleableType Sc] [SampleableType CKey] [SampleableType RKey] [SampleableType OutKey]

/-- Straight-line reduction from `PcsRootHealAdv` at corruption epoch `t_corr` to the single-epoch
broken-DH hybrid CKA game (`RevealDhSpec`) at challenge epoch `tStar = t_corr + 2`. -/
@[expose] def pcsToRevealDhImpl (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ) :
    QueryImpl (unifSpec + PcsRootHealSpec Sc Pt RKey OutKey)
      (StateT ((Party → ℕ) × RKey) (OracleComp (unifSpec + RevealDhSpec Sc Pt CKey))) where
  toFun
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
/-- `pcsToRevealDhRed` issues zero `probeDecaps` queries. -/
theorem pcsToRevealDhRed_zero_probe_queries (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    OracleComp.IsQueryBoundP
      (pcsToRevealDhRed (Sc := Sc) (Pt := Pt) (CKey := CKey) rootStep t_corr A)
      (isProbeQuery (Sc := Sc) (Pt := Pt) (CKey := CKey)) 0 := by
  unfold pcsToRevealDhRed
  have hstep : ∀ t st, OracleComp.IsQueryBoundP
      ((pcsToRevealDhImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) rootStep t_corr t).run st)
      (isProbeQuery (Sc := Sc) (Pt := Pt) (CKey := CKey)) 0 := fun t st => by
    rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · simp only [pcsToRevealDhImpl, StateT.run_lift]
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun _ => by simp [isProbeQuery]⟩
    · simp only [pcsToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun res => by cases res <;> simp [isProbeQuery]⟩
    · simp only [pcsToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc]
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun res => by cases res <;> simp [isProbeQuery]⟩
    · simp only [pcsToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc]
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun res => by cases res <;> simp [isProbeQuery]⟩
    · simp only [pcsToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind]
        refine ⟨Or.inl (by simp [isProbeQuery]), fun stA => ?_⟩
        simp only [isProbeQuery, ↓reduceIte]
        rw [isQueryBoundP_query_bind]
        exact ⟨Or.inl (by simp [isProbeQuery]), fun stB => by cases stA <;> cases stB <;> simp [isProbeQuery]⟩
      · simp
    · simp only [pcsToRevealDhImpl, StateT.run_lift]
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun _ => by simp [isProbeQuery]⟩
    · simp only [pcsToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc]
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun res => by cases res <;> simp [isProbeQuery]⟩
  refine (OracleComp.isQueryBoundP_bind (m := 0) (n := 0)
    (isQueryBoundP_liftProbTo_pred (fun _ => by simp [isProbeQuery]) _ 0) fun rk₀ _ => ?_).mono (by omega)
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  exact (OracleComp.isQueryBoundP_bind (m := 0) (n := 0)
    (isQueryBoundP_simulateQ_run_zero _ hstep A (fun _ => 0, rk₀)) fun _ _ => by simp).mono (by omega)

/-- Straight-line reduction from `PcsRootHealAdv` at `t_corr` to `rootHealPrf rootStep`. -/
@[expose] def pcsToRootPrfImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ) :
    QueryImpl (unifSpec + PcsRootHealSpec Sc Pt RKey OutKey)
      (StateT (PcsRootHealState Sc Pt RKey)
        (OracleComp (unifSpec + MACScheme.prfSpec RKey (RKey × OutKey)))) where
  toFun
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
/-- `pcsToRootPrfRed` makes at most `1` PRF query. -/
theorem pcsToRootPrfRed_at_most_one_query (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    OracleComp.IsQueryBoundP (pcsToRootPrfRed D K kdf rootStep t_corr A)
      (fun q => q.isRight = true) 1 := by
  let qRem : PcsRootHealState Sc Pt RKey → ℕ :=
    fun s => if t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B) then 0 else 1
  have hmono : ∀ (s : PcsRootHealState Sc Pt RKey) P st' lm' rk',
      qRem { cka :=
        { st := Function.update s.cka.st P st', epoch :=
          Function.update s.cka.epoch P (s.cka.epoch P + 1), b := s.cka.b, lastMsg := lm' }, rk := rk' } ≤ qRem s :=
    fun s P _ _ _ => by
      dsimp only [qRem]
      by_cases hge : t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B)
      · simp [hge, max_update_ge_of_ge hge (Nat.le_succ _)]
      · split_ifs <;> omega
  have hmain : ∀
    {α : Type} (oa : OracleComp (unifSpec + PcsRootHealSpec Sc Pt RKey OutKey) α) (s : PcsRootHealState Sc Pt RKey),
      OracleComp.IsQueryBoundP ((simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) oa).run s)
        (fun q => q.isRight = true) (qRem s) := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro _
      simp
    | query_bind t k ih =>
      intro s; simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        liftM_self, StateT.run_bind]
      rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
      · simp only [pcsToRootPrfImpl, StateT.run_lift, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind]
        exact ⟨Or.inl (by simp), fun _ => by simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]; exact ih _ s⟩
      · simp only [pcsToRootPrfImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
            StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
          exact (OracleComp.isQueryBoundP_bind (n := 0) (m := qRem s)
            (isQueryBoundP_liftProbTo_pred
              (fun _ => by simp) _ 0) fun _ _ => (ih _ _).mono (hmono s P _ _ _)).mono (by omega)
      · simp only [pcsToRootPrfImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
          exact (ih _ _).mono (hmono s P _ _ _)
      · simp only [pcsToRootPrfImpl, StateT.run_bind, StateT.run_get, pure_bind]
        cases s.cka.canReceive P
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
        cases s.cka.lastMsg
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind]
          exact (ih _ _).mono (hmono s P _ _ _)
      · simp only [pcsToRootPrfImpl, StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs <;> simp only [StateT.run_pure, pure_bind] <;> exact ih _ s
      · simp only [pcsToRootPrfImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
        exact ih _ s
      · simp only [pcsToRootPrfImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
        · have hcs : s.cka.canSend P = true := by cases h : s.cka.canSend P <;> simp_all
          have hne : (s.cka.epoch P + 1 != t_corr + 2) = false := by
            cases h : (s.cka.epoch P + 1 != t_corr + 2) <;> simp_all
          have heq : s.cka.epoch P + 1 = t_corr + 2 := by simpa [bne_iff_ne] using hne
          have hm := epoch_eq_max_of_canSend hcs
          simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
            StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
          rw [show qRem s = 1 by dsimp only [qRem]; rw [← hm]; simp; omega]
          refine (OracleComp.isQueryBoundP_bind (n := 0) (m := 1)
            (isQueryBoundP_liftProbTo_pred (fun _ => by simp) _ 0) fun r _ => ?_).mono (by omega)
          rw [isQueryBoundP_query_bind]
          refine ⟨Or.inr (by omega), fun res => ?_⟩
          simp only [Sum.isRight_inr, ↓reduceIte, Nat.sub_self]
          have hge := max_update_self_ge (epoch := s.cka.epoch) (P := P) (n := s.cka.epoch P + 1)
          rw [← show qRem
                { cka := s.cka.afterSend P ((hybridCkaScheme D K kdf).send (s.cka.st P) r).1
                    ((hybridCkaScheme D K kdf).send (s.cka.st P) r).2.1,
                  rk := res.1 } = 0 by simp [qRem, GameState.afterSend]; omega]
          exact ih _ _
  unfold pcsToRootPrfRed
  refine (OracleComp.isQueryBoundP_bind (n := 0) (m := 1)
    (isQueryBoundP_liftProbTo_pred (fun _ => by simp) _ 0) fun k _ =>
    (OracleComp.isQueryBoundP_bind (n := 0) (m := 1)
      (isQueryBoundP_liftProbTo_pred (fun _ => by simp) _ 0) fun rk₀ _ => ?_).mono (by omega)).mono (by omega)
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  have hqInit : qRem { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ } = 1 := by
    simp [qRem, CryptoGames.CKA.initState]
  exact (OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (hqInit ▸ hmain A _) fun _ _ => by simp).mono (by omega)

private def pcsRootHealCustomImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (healFn : RKey → CKey → ProbComp (RKey × OutKey)) :
    QueryImpl (unifSpec + PcsRootHealSpec Sc Pt RKey OutKey)
      (StateT (PcsRootHealState Sc Pt RKey) ProbComp) where
  toFun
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
private theorem revealDhBranch_pcsToRevealDh_eq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ) (b : Bool)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    revealDhBranch D K kdf 1 (t_corr + 2) b (pcsToRevealDhRed rootStep t_corr A) =ᵈ
      pcsRootHealCustomBranch D K kdf rootStep t_corr
        (if b then fun rk _ => do let I' ← ($ᵗ CKey : ProbComp CKey); pure (rootStep rk I')
         else fun rk I => pure (rootStep rk I)) A := by
  unfold revealDhBranch pcsToRevealDhRed pcsRootHealCustomBranch
  refine EvalDistEq.bind_right _ fun k => ?_
  let outer : QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey) (StateT (RevealDhState Sc Pt) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RevealDhState Sc Pt) ProbComp) +
      revealDhOracleImpl D K kdf 1 (t_corr + 2)
  change (simulateQ outer (liftProbTo ($ᵗ RKey : ProbComp RKey) >>= fun rk₀ =>
      (simulateQ (pcsToRevealDhImpl rootStep t_corr) A).run' (fun _ => 0, rk₀))).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b } =ᵈ _
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, outer, simulateQ_stateT_liftProbTo,
    bind_map_left, map_bind]
  refine EvalDistEq.bind_right _ fun rk₀ => ?_
  change (simulateQ outer ((simulateQ (pcsToRevealDhImpl rootStep t_corr) A).run' (fun _ => 0, rk₀))).run' _ =ᵈ _
  rw [simulateQ_run'_flatten]
  let Inv : ((Party → ℕ) × RKey) × RevealDhState Sc Pt → Prop := fun p => p.1.1 = p.2.base.epoch ∧ p.2.base.b = b
  let φ : ((Party → ℕ) × RKey) × RevealDhState Sc Pt → PcsRootHealState Sc Pt RKey :=
    fun p => { cka := { p.2.base with b := false }, rk := p.1.2 }
  refine evalDistEq_simulateQ_run'_of_map _ _ Inv φ (fun t ⟨⟨ep, rk⟩, s⟩ ⟨hep, hb⟩ => ?_)
    (fun t ⟨⟨ep, rk⟩, s⟩ ⟨hep, hb⟩ => ?_) A ⟨rfl, rfl⟩
  · dsimp only at hep hb; rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P) <;> intro z hz
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
        outer, StateT.run_bind, StateT.run_pure, map_bind, map_pure, mem_support_bind_iff,
        mem_support_pure_iff] at hz
      rcases hz with ⟨w, hw, rfl⟩; have hw2 := mem_support_liftTarget_ofLift_run hw; exact ⟨hw2 ▸ hep, hw2 ▸ hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      by_cases h1 : decide (t_corr + 2 ≤ ep P + 1) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
      · have hne : (s.base.epoch P + 1 == t_corr + 2) = false := by
          simp only [beq_eq_false_iff_ne]
          rw [← hep]
          simp at h1
          omega
        simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, simulateQ_bind,
          simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_get, pure_bind, hne,
          Bool.or_false] at hz
        cases hcs : s.base.canSend P <;> simp only [hcs, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure, map_bind, map_pure,
          mem_support_bind_iff, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact ⟨hep, hb⟩
        · rcases hz with ⟨_, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl, StateT.run_bind,
        StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendWithAdversaryCoinsImpl] at hz
      split_ifs at hz <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        simulateQ_pure, map_pure, mem_support_pure_iff] at hz <;> rcases hz with rfl
      · exact ⟨hep, hb⟩
      · exact ⟨by simp [GameState.afterSend, hep], hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl, StateT.run_bind,
        StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl] at hz
      cases hcr : s.base.canReceive P
      · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
      · cases hm : s.base.lastMsg <;> simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz <;> rcases hz with rfl
        · exact ⟨hep, hb⟩
        · exact ⟨by simp [GameState.afterReceive, hep], hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      by_cases h1 : decide (max (ep .A) (ep .B) ≤ t_corr) = true
      · have hall : s.base.allowCorr (t_corr + 2) = true := by
          simp only [GameState.allowCorr, ← hep, decide_eq_true_eq] at h1 ⊢
          omega
        simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
          simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl, StateT.run_get, hall,
          Bool.true_or, StateT.run_pure, pure_bind, map_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl, StateT.run_lift,
        simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, revealDhExposureImpl, StateT.run_bind,
        StateT.run_get, StateT.run_pure, pure_bind, map_pure, mem_support_pure_iff] at hz
      rcases hz with rfl; exact ⟨hep, hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl, StateT.run_bind,
        StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhOracleImpl, revealDhChallImpl] at hz
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != t_corr + 2) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
      · cases hb' : s.base.b <;> simp only [h1, hb', Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure,
          map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
        · rcases hz with ⟨_, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
        · rcases hz with ⟨_, _, _, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
  · dsimp only at hep hb; rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · simp [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl, pcsRootHealCustomImpl, outer]
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
      rw [show ({ s.base with b := false } : GameState _ _).canSend P = s.base.canSend P from rfl,
        show ({ s.base with b := false } : GameState _ _).epoch P = ep P by simp [hep]]
      by_cases h1 : decide (t_corr + 2 ≤ ep P + 1) = true
      · simp only [h1, ↓reduceIte, Bool.or_true, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · have hne : (s.base.epoch P + 1 == t_corr + 2) = false := by
          simp only [beq_eq_false_iff_ne]
          rw [← hep]
          simp at h1
          omega
        simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.or_false, StateT.run_bind, StateT.run_lift,
          simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
          StateT.run_get, pure_bind, hne]
        cases s.base.canSend P <;> simp [GameState.afterSend]
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
        simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
        CryptoGames.CKA.sendWithAdversaryCoinsImpl]
      rw [show ({ s.base with b := false } : GameState _ _).canSend P = s.base.canSend P from rfl,
        show decide (({ s.base with b := false } : GameState _ _).epoch P + 1 ≤ t_corr) =
          decide (s.base.epoch P + 1 + 2 ≤ t_corr + 2) by simp]
      split_ifs <;> simp [GameState.afterSend]
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
        simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl]
      rw [show ({ s.base with b := false } : GameState _ _).canReceive P = s.base.canReceive P from rfl,
        show ({ s.base with b := false } : GameState _ _).lastMsg = s.base.lastMsg from rfl]
      cases s.base.canReceive P <;> cases hlm : s.base.lastMsg <;> simp [hlm, GameState.afterReceive]
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, hep]
      by_cases h1 : decide (max (s.base.epoch .A) (s.base.epoch .B) ≤ t_corr) = true
      · have hall : s.base.allowCorr (t_corr + 2) = true := by
          simp only [GameState.allowCorr, decide_eq_true_eq] at h1 ⊢
          omega
        simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
          simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl, StateT.run_get, hall,
          Bool.true_or, StateT.run_pure, pure_bind, map_pure]
        exact EvalDistEq.rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
    · simp [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl, pcsRootHealCustomImpl,
        outer, revealDhOracleImpl, revealDhExposureImpl]
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRevealDhImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
        simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, revealDhChallImpl]
      rw [show ({ s.base with b := false } : GameState _ _).canSend P = s.base.canSend P from rfl]
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != t_corr + 2) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · cases b <;> simp only [h1, hb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure, map_bind, map_pure,
          GameState.afterSend] <;> exact EvalDistEq.rfl

omit [DecidableEq RKey] [SampleableType CKey] in
/-- Direct relational equivalence `pcsRootHealBranch ... b =ᵈ pcsRootHealCustomBranch ...` for both
`b = false` (real `rootStep`) and `b = true` (uniform `(rk', ok')`, where `rk` is never read again). -/
private theorem pcsRootHealBranch_eq_custom (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ) (b : Bool)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    pcsRootHealBranch D K kdf rootStep t_corr b A =ᵈ
      pcsRootHealCustomBranch D K kdf rootStep t_corr
        (if b then fun _ _ => ($ᵗ (RKey × OutKey) : ProbComp (RKey × OutKey)) else fun rk I =>
          pure (rootStep rk I)) A := by
  unfold pcsRootHealBranch pcsRootHealCustomBranch
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun rk₀ => ?_
  let R : PcsRootHealState Sc Pt RKey → PcsRootHealState Sc Pt RKey → Prop :=
    fun s₁ s₂ => s₁.cka = { s₂.cka with b := b } ∧ s₂.cka.b =
      false ∧ (max (s₂.cka.epoch .A) (s₂.cka.epoch .B) < t_corr + 2 → s₁.rk = s₂.rk)
  refine evalDistEq_simulateQ_run'_of_rel _ _ R (fun t s₁ s₂ ⟨hcka, hb2, hrk⟩ k₁ k₂ hk => ?_) A ⟨rfl, rfl, fun _ => rfl⟩
  have hcanSend : ∀ P, s₁.cka.canSend P = s₂.cka.canSend P := fun P => by rw [hcka]; rfl
  have hcanRecv : ∀ P, s₁.cka.canReceive P = s₂.cka.canReceive P := fun P => by rw [hcka]; rfl
  have hep : s₁.cka.epoch = s₂.cka.epoch := by rw [hcka]
  have hst : s₁.cka.st = s₂.cka.st := by rw [hcka]
  have hlm : s₁.cka.lastMsg = s₂.cka.lastMsg := by rw [hcka]
  have hb1 : s₁.cka.b = b := by rw [hcka]
  rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
  · simp only [QueryImpl.add_apply_inl, pcsRootHealCustomImpl]
    change ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s₁)) >>= (fun z => k₁ z.1 z.2) =ᵈ
      ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s₂)) >>= (fun z => k₂ z.1 z.2)
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.bind_right _ fun a => hk a s₁ s₂ ⟨hcka, hb2, hrk⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
      pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, hcanSend, hep]
    by_cases h1 : (!(s₂.cka.canSend P) || decide (t_corr + 2 ≤ s₂.cka.epoch P + 1)) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
      exact hk none s₁ s₂ ⟨hcka, hb2, hrk⟩
    · have hcs : s₂.cka.canSend P = true := by cases h : s₂.cka.canSend P <;> simp_all
      have hltS : s₂.cka.epoch P + 1 < t_corr + 2 := by
        by_contra h
        simp [show t_corr + 2 ≤ s₂.cka.epoch P + 1 by omega] at h1
      have hm := epoch_eq_max_of_canSend hcs
      have hrkEq : s₁.rk = s₂.rk := hrk (by omega)
      simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc, hst, hrkEq]
      exact EvalDistEq.bind_right _ fun _ => hk _ _ _ ⟨by simp [GameState.afterSend, hcka], hb2, fun _ => rfl⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
      pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, hcanSend, hep]
    by_cases h1 : (!(s₂.cka.canSend P) || !decide (s₂.cka.epoch P + 1 ≤ t_corr)) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
      exact hk none s₁ s₂ ⟨hcka, hb2, hrk⟩
    · have hcs : s₂.cka.canSend P = true := by cases h : s₂.cka.canSend P <;> simp_all
      have hle : s₂.cka.epoch P + 1 ≤ t_corr := by
        by_contra h
        simp [h] at h1
      have hm := epoch_eq_max_of_canSend hcs
      have hrkEq : s₁.rk = s₂.rk := hrk (by omega)
      simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
        pure_bind, hst, hrkEq]
      exact hk _ _ _ ⟨by simp [GameState.afterSend, hcka], hb2, fun _ => rfl⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
      pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, hcanRecv, hlm]
    cases hcr : s₂.cka.canReceive P
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
      exact hk none s₁ s₂ ⟨hcka, hb2, hrk⟩
    cases hm : s₂.cka.lastMsg
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      exact hk none s₁ s₂ ⟨hcka, hb2, hrk⟩
    · rename_i T
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, pure_bind, hst]
      have hmeq := max_afterReceive_eq (γ := ((hybridCkaScheme D K kdf).receive (s₂.cka.st P) T).1) hcr
      exact hk (some ()) _ _ ⟨by simp [GameState.afterReceive, hcka], hb2, fun hlt => hrk (hmeq ▸ hlt)⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
      pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, hep, hst]
    by_cases h1 : decide (max (s₂.cka.epoch .A) (s₂.cka.epoch .B) ≤ t_corr) = true
    · have hrkEq : s₁.rk = s₂.rk := hrk (by simp only [decide_eq_true_eq] at h1; omega)
      simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, hrkEq]
      exact hk _ s₁ s₂ ⟨hcka, hb2, hrk⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      exact hk none s₁ s₂ ⟨hcka, hb2, hrk⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsRootHealOracleImpl,
      pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hst]
    exact hk _ s₁ s₂ ⟨hcka, hb2, hrk⟩
  · simp only [QueryImpl.add_apply_inr, pcsRootHealOracleImpl, pcsRootHealCustomImpl, StateT.run_bind,
      StateT.run_get, pure_bind, hcanSend, hep]
    by_cases h1 : (!(s₂.cka.canSend P) || s₂.cka.epoch P + 1 != t_corr + 2) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
      exact hk none s₁ s₂ ⟨hcka, hb2, hrk⟩
    · have hcs : s₂.cka.canSend P = true := by cases h : s₂.cka.canSend P <;> simp_all
      have hne : (s₂.cka.epoch P + 1 != t_corr + 2) = false := by
        cases h : (s₂.cka.epoch P + 1 != t_corr + 2) <;> simp_all
      have heq : s₂.cka.epoch P + 1 = t_corr + 2 := by simpa [bne_iff_ne] using hne
      have hm := epoch_eq_max_of_canSend hcs
      have hrkEq : s₁.rk = s₂.rk := hrk (by omega)
      have hge := max_update_self_ge (epoch := s₂.cka.epoch) (P := P) (n := s₂.cka.epoch P + 1)
      cases b <;> simp only [h1, hb1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
        StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, hst, hrkEq]
      · exact EvalDistEq.bind_right _ fun _ => hk _ _ _ ⟨by simp [GameState.afterSend, hcka], hb2, fun _ => rfl⟩
      · refine EvalDistEq.bind_right _ fun r => ?_
        have hprod := (evalDistEq_uniformSample_prod (α := RKey) (β := OutKey)).bind_left
          (fun res : RKey × OutKey => k₂ (some (((hybridCkaScheme D K kdf).send (s₂.cka.st P) r).2.1, res.1, res.2))
            { cka := s₂.cka.afterSend P ((hybridCkaScheme D K kdf).send (s₂.cka.st P) r).1
                ((hybridCkaScheme D K kdf).send (s₂.cka.st P) r).2.1,
              rk := res.1 })
        refine EvalDistEq.trans ?_ (by simpa only [bind_assoc, pure_bind] using hprod.symm)
        exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
          hk _ _ _
            ⟨by simp [GameState.afterSend, hcka], hb2, fun hlt => by simp only [GameState.afterSend] at hlt; omega⟩

omit [SampleableType CKey] in
/-- Unified simulation coupling for `pcsToRootPrfImpl` across both `b = true` and `b = false`. -/
private theorem pcsToRootPrf_sim_eq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (b : Bool) (K_prf : CKey) (k : HybridKey Sc) (rk₀ : RKey)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    let prfOuter : QueryImpl (unifSpec + MACScheme.prfSpec RKey (RKey × OutKey))
        (StateT (MACScheme.PRFState CKey RKey (RKey × OutKey)) ProbComp) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (MACScheme.PRFState CKey RKey (RKey × OutKey)) ProbComp) + MACScheme.prfEval (rootHealPrf rootStep)
    (simulateQ prfOuter
      ((simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) A).run'
        { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk :=
          rk₀ })).run' { key := K_prf, b, table := [] } =ᵈ
    (simulateQ
      (pcsRootHealCustomImpl D K kdf rootStep t_corr
        (if b then fun _ _ => ($ᵗ (RKey × OutKey) : ProbComp (RKey × OutKey)) else fun rk _ =>
          pure (rootStep rk K_prf))) A).run'
            { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ } := by
  intro prfOuter
  rw [simulateQ_run'_flatten]
  let Inv : PcsRootHealState Sc Pt RKey × MACScheme.PRFState CKey RKey (RKey × OutKey) → Prop :=
    fun p => p.2.key = K_prf ∧ p.2.b =
      b ∧ (b = true → max (p.1.cka.epoch .A) (p.1.cka.epoch .B) < t_corr + 2 → p.2.table = [])
  refine evalDistEq_simulateQ_run'_of_map _ _ Inv Prod.fst (fun t ⟨s, ps⟩ ⟨hk, hb, htab⟩ => ?_)
    (fun t ⟨s, ps⟩ ⟨hk, hb, htab⟩ => ?_) A ⟨rfl, rfl, fun _ _ => rfl⟩
  · dsimp only at hk hb htab; rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P) <;> intro z hz
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
        QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
        prfOuter, StateT.run_bind, StateT.run_pure, map_bind, map_pure, mem_support_bind_iff,
        mem_support_pure_iff] at hz
      rcases hz with ⟨w, hw, rfl⟩; have hw2 :=
                  mem_support_liftTarget_ofLift_run hw; exact ⟨hw2 ▸ hk, hw2 ▸ hb, fun hbt hlt => hw2 ▸ htab hbt hlt⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hk, hb, htab⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, prfOuter,
          simulateQ_stateT_liftProbTo, bind_map_left, map_bind, map_pure, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩
        exact ⟨hk, hb, fun hbt hlt =>
          htab hbt
            (by have :=
                 max_update_ge_of_ge (epoch := s.cka.epoch) (P := P) (n := s.cka.epoch P + 1) le_rfl
                   (Nat.le_succ _); simp only [GameState.afterSend] at hlt; omega)⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set, StateT.run_pure,
          pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz <;> rcases hz with rfl
      · exact ⟨hk, hb, htab⟩
      · exact ⟨hk, hb, fun hbt hlt =>
          htab hbt
            (by have :=
                 max_update_ge_of_ge (epoch := s.cka.epoch) (P := P) (n := s.cka.epoch P + 1) le_rfl
                   (Nat.le_succ _); simp only [GameState.afterSend] at hlt; omega)⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      cases hcr : s.cka.canReceive P
      · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hk, hb, htab⟩
      · cases hm : s.cka.lastMsg <;> simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz <;> rcases hz with rfl
        · exact ⟨hk, hb, htab⟩
        · rename_i T
          have hmeq := max_afterReceive_eq (γ := ((hybridCkaScheme D K kdf).receive (s.cka.st P) T).1) hcr
          exact ⟨hk, hb, fun hbt hlt => htab hbt (hmeq ▸ hlt)⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      split_ifs at hz <;> simp only [StateT.run_pure, simulateQ_pure, map_pure,
        mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact ⟨hk, hb, htab⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl, StateT.run_bind,
        StateT.run_get, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hk, hb, htab⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hk, hb, htab⟩
      · cases b
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, simulateQ_query_apply,
            QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, hb, map_bind, map_pure,
            mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact ⟨hk, hb, fun h => by cases h⟩
        · have hcs : s.cka.canSend P = true := by cases h : s.cka.canSend P <;> simp_all
          have hne : (s.cka.epoch P + 1 != t_corr + 2) = false := by
            cases h : (s.cka.epoch P + 1 != t_corr + 2) <;> simp_all
          have heq : s.cka.epoch P + 1 = t_corr + 2 := by simpa [bne_iff_ne] using hne
          have hm := epoch_eq_max_of_canSend hcs
          have htab0 : ps.table = [] := htab rfl (by omega)
          simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, simulateQ_query_apply,
            QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, hb, htab0, List.lookup_nil,
            liftM_stateT_run, map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, _, _, rfl⟩; have hge :=
                      max_update_self_ge (epoch := s.cka.epoch) (P := P) (n := s.cka.epoch P + 1)
          exact ⟨hk, rfl, fun _ hlt => by simp only [GameState.afterSend] at hlt; omega⟩
  · dsimp only at hk hb htab; rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · simp [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl, pcsRootHealCustomImpl, prfOuter]
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, liftM_stateT_run, simulateQ_bind, simulateQ_pure,
          prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, map_bind, map_pure]
        exact EvalDistEq.rfl
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs <;> simp
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
      cases s.cka.canReceive P <;> cases s.cka.lastMsg <;> simp
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs <;> simp
    · simp [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl, pcsRootHealCustomImpl]
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsToRootPrfImpl,
        pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · cases b
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, liftM_stateT_run, simulateQ_bind,
            simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, simulateQ_query_apply,
            QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, rootHealPrf, hk, hb, map_bind,
            map_pure]
          exact EvalDistEq.rfl
        · have hcs : s.cka.canSend P = true := by cases h : s.cka.canSend P <;> simp only [h,
                                                   Bool.not_false, Bool.true_or, not_true_eq_false] at h1 ⊢
          have hne : (s.cka.epoch P + 1 != t_corr + 2) = false := by
            cases h : (s.cka.epoch P + 1 != t_corr + 2) <;> simp only [h, Bool.or_true, not_true_eq_false] at h1 ⊢
          have heq : s.cka.epoch P + 1 = t_corr + 2 := by simpa [bne_iff_ne] using hne
          have hm := epoch_eq_max_of_canSend hcs
          have htab0 : ps.table = [] := htab rfl (by omega)
          simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, liftM_stateT_run, simulateQ_bind,
            simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, simulateQ_query_apply,
            QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, hb, htab0, List.lookup_nil,
            map_bind, map_pure]
          exact EvalDistEq.rfl

private theorem hop2_rootHealPrf (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    𝒟[pcsRootHealBranch D K kdf rootStep t_corr true A].boolDist
      𝒟[pcsRootHealCustomBranch D K kdf rootStep t_corr
          (fun rk _ => do let I' ← ($ᵗ CKey : ProbComp CKey); pure (rootStep rk I')) A] =
      (rootHealPrf rootStep).prfAdvantage (pcsToRootPrfRed D K kdf rootStep t_corr A) := by
  rw [prfAdvantage_eq_boolDist, (pcsRootHealBranch_eq_custom D K kdf rootStep t_corr true A).evalDist_eq]
  simp only [↓reduceIte]
  have hbranch : ∀ b : Bool, (rootHealPrf rootStep).branch b (pcsToRootPrfRed D K kdf rootStep t_corr A) =ᵈ
      (do let K_prf ← ($ᵗ CKey : ProbComp CKey); let k ← ($ᵗ
                                                         (HybridKey Sc) :
                                                           ProbComp _); let rk₀ ← ($ᵗ RKey : ProbComp RKey)
          (simulateQ
            (pcsRootHealCustomImpl D K kdf rootStep t_corr
              (if b then fun _ _ => ($ᵗ (RKey × OutKey) : ProbComp _) else fun rk _ =>
                pure (rootStep rk K_prf))) A).run'
                  { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk := rk₀ }) := fun b => by
    unfold MACScheme.branch pcsToRootPrfRed
    refine EvalDistEq.bind_right _ fun K_prf => ?_
    let prfOuter :
      QueryImpl (unifSpec + MACScheme.prfSpec RKey (RKey × OutKey))
        (StateT (MACScheme.PRFState CKey RKey (RKey × OutKey)) ProbComp) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (MACScheme.PRFState CKey RKey (RKey × OutKey)) ProbComp) + MACScheme.prfEval (rootHealPrf rootStep)
    change (simulateQ prfOuter
      (liftProbTo ($ᵗ (HybridKey Sc) : ProbComp _) >>= fun k => liftProbTo ($ᵗ RKey : ProbComp _) >>= fun rk₀ =>
      (simulateQ (pcsToRootPrfImpl D K kdf rootStep t_corr) A).run'
        { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, rk :=
          rk₀ })).run' { key := K_prf, b, table := [] } =ᵈ _
    simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, prfOuter, simulateQ_stateT_liftProbTo,
      bind_map_left, map_bind]
    exact EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun rk₀ =>
      pcsToRootPrf_sim_eq D K kdf rootStep t_corr b K_prf k rk₀ A
  have hTrue : (rootHealPrf rootStep).branch true (pcsToRootPrfRed D K kdf rootStep t_corr A) =ᵈ
      pcsRootHealCustomBranch D K kdf rootStep t_corr (fun _ _ => ($ᵗ (RKey × OutKey) : ProbComp _)) A := by
    have h := hbranch true
    simp only [↓reduceIte] at h
    exact h.trans (evalDistEq_bind_const_sample _)
  let usedHeal : PcsRootHealState Sc Pt RKey → Bool :=
    fun s => decide (t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B))
  let hLazy :=
    pcsRootHealCustomImpl D K kdf rootStep t_corr
      (fun rk _ => do let I' ← ($ᵗ CKey : ProbComp CKey); pure (rootStep rk I'))
  let hEag (K_prf : CKey) := pcsRootHealCustomImpl D K kdf rootStep t_corr (fun rk _ => pure (rootStep rk K_prf))
  have hNonHeal : ∀ (t : (unifSpec + PcsRootHealSpec Sc Pt RKey OutKey).Domain), (∀ P, t ≠ .inr (.inr P)) →
      ∀ s K_prf, (hEag K_prf t).run s = (hLazy t).run s ∧ ∀ z ∈ support ((hLazy t).run s), usedHeal z.2 =
        usedHeal s := fun t hne s K_prf => by
    rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · exact ⟨rfl, fun z hz => by rw [mem_support_liftTarget_ofLift_run hz]⟩
    · refine ⟨rfl, fun z hz => ?_⟩
      simp only [hLazy, pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.cka.canSend P) || decide (t_corr + 2 ≤ s.cka.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩
        have hltS : s.cka.epoch P + 1 < t_corr + 2 := by
          by_contra h
          simp [show t_corr + 2 ≤ s.cka.epoch P + 1 by omega] at h1
        by_cases hge : t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B)
        · simp only [usedHeal, GameState.afterSend, decide_eq_true hge,
            decide_eq_true (max_update_ge_of_ge hge (Nat.le_succ _))]
        · have hlt' :
            ¬(t_corr + 2 ≤
              max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
                (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B)) := by
            cases P <;> simp <;> omega
          simp only [usedHeal, GameState.afterSend, decide_eq_false hge, decide_eq_false hlt']
    · refine ⟨rfl, fun z hz => ?_⟩
      simp only [hLazy, pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr)) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set, StateT.run_pure,
          pure_bind, mem_support_pure_iff] at hz <;> rcases hz with rfl
      · rfl
      · have hle : s.cka.epoch P + 1 ≤ t_corr := by
          by_contra h
          simp [h] at h1
        by_cases hge : t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B)
        · simp only [usedHeal, GameState.afterSend, decide_eq_true hge,
            decide_eq_true (max_update_ge_of_ge hge (Nat.le_succ _))]
        · have hlt' :
            ¬(t_corr + 2 ≤
              max (Function.update s.cka.epoch P (s.cka.epoch P + 1) .A)
                (Function.update s.cka.epoch P (s.cka.epoch P + 1) .B)) := by
            cases P <;> simp <;> omega
          simp only [usedHeal, GameState.afterSend, decide_eq_false hge, decide_eq_false hlt']
    · refine ⟨rfl, fun z hz => ?_⟩
      simp only [hLazy, pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hcr : s.cka.canReceive P
      · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl
        rfl
      cases hm : s.cka.lastMsg <;> simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;> rcases hz with rfl
      · rfl
      · rename_i T
        simp only [usedHeal, max_afterReceive_eq (γ := ((hybridCkaScheme D K kdf).receive (s.cka.st P) T).1) hcr]
    · refine ⟨rfl, fun z hz => ?_⟩
      simp only [hLazy, pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split_ifs at hz <;> simp only [StateT.run_pure, mem_support_pure_iff] at hz <;> rcases hz with rfl <;> rfl
    · refine ⟨rfl, fun z hz => ?_⟩
      simp only [hLazy, pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, StateT.run_pure,
        pure_bind, mem_support_pure_iff] at hz; rcases hz with rfl; rfl
    · exact absurd rfl (hne P)
  have hFalse : (rootHealPrf rootStep).branch false (pcsToRootPrfRed D K kdf rootStep t_corr A) =ᵈ
      pcsRootHealCustomBranch D K kdf rootStep t_corr
        (fun rk _ => do let I' ← ($ᵗ CKey : ProbComp CKey); pure (rootStep rk I')) A := by
    refine (hbranch false).trans ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (evalDistEq_bind_swap _ ($ᵗ (HybridKey Sc) : ProbComp _) _).trans
      (EvalDistEq.bind_right _ fun k =>
        (evalDistEq_bind_swap _ ($ᵗ RKey : ProbComp RKey) _).trans (EvalDistEq.bind_right _ fun rk₀ => ?_))
    refine eager_eq_lazy_single_use hLazy hEag usedHeal (fun K_prf t s hu => ?_) (fun t s hu => ?_) A _
      (by simp [usedHeal, CryptoGames.CKA.initState])
    · by_cases hH : ∃ P, t = .inr (.inr P)
      · rcases hH with ⟨P, rfl⟩
        have hge : t_corr + 2 ≤ max (s.cka.epoch .A) (s.cka.epoch .B) := by simpa [usedHeal] using hu
        have href : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true := by
          cases hcs : s.cka.canSend P
          · simp
          · have hm := epoch_eq_max_of_canSend hcs
            simp only [Bool.not_true, Bool.false_or, bne_iff_ne]
            omega
        exact ⟨by simp only [hEag, hLazy, pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind,
                   href, ↓reduceIte, StateT.run_pure], fun z hz => by
          simp only [hLazy, pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, href,
            ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact hu⟩
      · obtain ⟨heq, hpres⟩ := hNonHeal t (fun P h => hH ⟨P, h⟩) s K_prf
        exact ⟨heq, fun z hz => (hpres z hz).trans hu⟩
    · by_cases hH : ∃ P, t = .inr (.inr P)
      · rcases hH with ⟨P, rfl⟩
        by_cases h1 : (!(s.cka.canSend P) || s.cka.epoch P + 1 != t_corr + 2) = true
        · exact Or.inl fun _ =>
            ⟨by simp only [hEag, hLazy, pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, h1,
                 ↓reduceIte, StateT.run_pure], fun z hz => by
            simp only [hLazy, pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, h1,
              ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact hu⟩
        · refine Or.inr ⟨?_, fun K_prf z hz => ?_⟩
          · simp only [hEag, hLazy, pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind,
              h1, Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
              bind_assoc]
            exact evalDistEq_bind_swap ($ᵗ CKey : ProbComp CKey) ($ᵗ (HybridCoins Sc) : ProbComp _) _
          · simp only [hEag, pcsRootHealCustomImpl, StateT.run_bind, StateT.run_get, pure_bind, h1,
              Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
              bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, rfl⟩
            have hne : (s.cka.epoch P + 1 != t_corr + 2) = false := by
              cases h : (s.cka.epoch P + 1 != t_corr + 2) <;> simp_all
            have heq : s.cka.epoch P + 1 = t_corr + 2 := by simpa [bne_iff_ne] using hne
            have hge := max_update_self_ge (epoch := s.cka.epoch) (P := P) (n := s.cka.epoch P + 1)
            simp only [usedHeal, GameState.afterSend, decide_eq_true_eq]
            omega
      · exact Or.inl fun K_prf =>
          let ⟨heq, hpres⟩ := hNonHeal t (fun P h => hH ⟨P, h⟩) s K_prf; ⟨heq, fun z hz => (hpres z hz).trans hu⟩
  rw [hTrue.evalDist_eq, hFalse.evalDist_eq]

/-- **Post-Compromise Root-Key Healing Under Broken Classical DH (Main Single-Epoch PCS Theorem).** -/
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
  have h1Eq : 𝒟[G1].boolDist 𝒟[pcsRootHealBranch D K kdf rootStep t_corr false A] =
      revealDhAdvantage D K kdf 1 (t_corr + 2) (pcsToRevealDhRed rootStep t_corr A) := by
    rw [revealDhAdvantage_eq_boolDist,
      (revealDhBranch_pcsToRevealDh_eq D K kdf rootStep t_corr true A).evalDist_eq,
      (revealDhBranch_pcsToRevealDh_eq D K kdf rootStep t_corr false A).evalDist_eq,
      (pcsRootHealBranch_eq_custom D K kdf rootStep t_corr false A).evalDist_eq]
    rfl
  rw [hop2_rootHealPrf D K kdf rootStep t_corr A, h1Eq] at htri
  calc _ ≤ _ + revealDhAdvantage D K kdf 1 (t_corr + 2) (pcsToRevealDhRed rootStep t_corr A) := htri
    _ ≤ _ + _ := add_le_add le_rfl (revealDhAdvantage_le_pq D K kdf δ_mlkem hCorr (t_corr + 2) _)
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

/-- Concrete Signal SPQR V1 `spqrChainNextRootStep` Post-Compromise Healing Corollary. -/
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

/-! ## 2. Multi-Step `PRFPRNG` Post-Compromise Healing Under Broken Classical DH -/

section PcsPrfPrng

variable {Sc Pt CKey RKey RState OutKey : Type} [Zero Pt] [DecidableEq CKey]
  [SampleableType Sc] [SampleableType CKey] [SampleableType RKey] [SampleableType OutKey]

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
  congr 2; exact bind_congr fun b => by cases b <;> simp

/-- Straight-line reduction from `PcsPrfPrngAdv` at `t_corr` to `RevealDhSpec` at `tStar = t_corr + 2`. -/
@[expose] def pcsPrngToRevealDhImpl (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ) :
    QueryImpl (unifSpec + PcsPrfPrngSpec Sc Pt RState OutKey)
      (StateT ((Party → ℕ) × RState) (OracleComp (unifSpec + RevealDhSpec Sc Pt CKey))) where
  toFun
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
  have hstep : ∀ t st, OracleComp.IsQueryBoundP
      ((pcsPrngToRevealDhImpl (Sc := Sc) (Pt := Pt) prng t_corr t).run st)
      (isProbeQuery (Sc := Sc) (Pt := Pt) (CKey := CKey)) 0 := fun t st => by
    rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · simp only [pcsPrngToRevealDhImpl, StateT.run_lift]
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun _ => by simp [isProbeQuery]⟩
    · simp only [pcsPrngToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun res => by cases res <;> simp [isProbeQuery]⟩
    · simp only [pcsPrngToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc]
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun res => by cases res <;> simp [isProbeQuery]⟩
    · simp only [pcsPrngToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc]
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun res => by cases res <;> simp [isProbeQuery]⟩
    · simp only [pcsPrngToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind]
        refine ⟨Or.inl (by simp [isProbeQuery]), fun stA => ?_⟩
        simp only [isProbeQuery, ↓reduceIte]
        rw [isQueryBoundP_query_bind]
        exact ⟨Or.inl (by simp [isProbeQuery]), fun stB => by cases stA <;> cases stB <;> simp [isProbeQuery]⟩
      · simp
    · simp only [pcsPrngToRevealDhImpl, StateT.run_lift]
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun _ => by simp [isProbeQuery]⟩
    · simp only [pcsPrngToRevealDhImpl, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases h1 : (!decide (t_corr + 2 ≤ st.1 P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, isQueryBoundP_pure]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (st.1 P + 1 == t_corr + 2) = true <;>
          simp only [h2, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind] <;>
          (rw [isQueryBoundP_query_bind]; exact
            ⟨Or.inl (by simp [isProbeQuery]), fun res => by cases res <;> simp [isProbeQuery]⟩)
  refine (OracleComp.isQueryBoundP_bind (m := 0) (n := 0)
    (isQueryBoundP_liftProbTo_pred (fun _ => by simp [isProbeQuery]) _ 0) fun kr _ => ?_).mono (by omega)
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  exact (OracleComp.isQueryBoundP_bind (m := 0) (n := 0)
    (isQueryBoundP_simulateQ_run_zero _ hstep A (fun _ => 0, prng.init kr)) fun _ _ => by simp).mono (by omega)

/-- Straight-line reduction from `PcsPrfPrngAdv` at `t_corr` to ACD19 `PRFPRNG.spec` (Hop 2). -/
@[expose] def pcsPrngToPrngImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (t_corr : ℕ) :
    QueryImpl (unifSpec + PcsPrfPrngSpec Sc Pt RState OutKey)
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + PRFPRNG.spec RState CKey OutKey))) where
  toFun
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

private def pcsPrngMidImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ) (bHeal : Bool) :
    QueryImpl (unifSpec + PcsPrfPrngSpec Sc Pt RState OutKey)
      (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) where
  toFun
  | .inl u =>
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) u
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

omit [DecidableEq CKey] [SampleableType OutKey] in
private theorem revealDhBranch_pcsPrngToRevealDh_eq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ) (b : Bool)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) :
    revealDhBranch D K kdf 1 (t_corr + 2) b (pcsPrngToRevealDhRed prng t_corr A) =ᵈ
      pcsPrngMidBranch D K kdf prng t_corr b A := by
  unfold revealDhBranch pcsPrngToRevealDhRed pcsPrngMidBranch
  refine EvalDistEq.bind_right _ fun k => ?_
  let outer : QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey) (StateT (RevealDhState Sc Pt) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RevealDhState Sc Pt) ProbComp) +
      revealDhOracleImpl D K kdf 1 (t_corr + 2)
  change (simulateQ outer (liftProbTo ($ᵗ RKey : ProbComp RKey) >>= fun kr =>
      (simulateQ (pcsPrngToRevealDhImpl prng t_corr) A).run' (fun _ => 0, prng.init kr))).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b } =ᵈ _
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, outer, simulateQ_stateT_liftProbTo,
    bind_map_left, map_bind]
  refine EvalDistEq.bind_right _ fun kr => ?_
  change (simulateQ outer
    ((simulateQ (pcsPrngToRevealDhImpl prng t_corr) A).run' (fun _ => 0, prng.init kr))).run' _ =ᵈ _
  rw [simulateQ_run'_flatten]
  let Inv : ((Party → ℕ) × RState) × RevealDhState Sc Pt → Prop := fun p => p.1.1 = p.2.base.epoch ∧ p.2.base.b = b
  let φ : ((Party → ℕ) × RState) × RevealDhState Sc Pt → PcsPrfPrngState Sc Pt RState :=
    fun p => { cka := { p.2.base with b := false }, σ := p.1.2 }
  refine evalDistEq_simulateQ_run'_of_map _ _ Inv φ (fun t ⟨⟨ep, σ⟩, s⟩ ⟨hep, hb⟩ => ?_)
    (fun t ⟨⟨ep, σ⟩, s⟩ ⟨hep, hb⟩ => ?_) A ⟨rfl, rfl⟩
  · dsimp only at hep hb; rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P) <;> intro z hz
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
        outer, StateT.run_bind, StateT.run_pure, map_bind, map_pure, mem_support_bind_iff,
        mem_support_pure_iff] at hz
      rcases hz with ⟨w, hw, rfl⟩; have hw2 := mem_support_liftTarget_ofLift_run hw; exact ⟨hw2 ▸ hep, hw2 ▸ hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      by_cases h1 : decide (t_corr + 2 ≤ ep P + 1) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
      · have hne : (s.base.epoch P + 1 == t_corr + 2) = false := by
          simp only [beq_eq_false_iff_ne]
          rw [← hep]
          simp at h1
          omega
        simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, simulateQ_bind,
          simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_get, pure_bind, hne,
          Bool.or_false] at hz
        cases hcs : s.base.canSend P <;> simp only [hcs, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure, map_bind, map_pure,
          mem_support_bind_iff, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact ⟨hep, hb⟩
        · rcases hz with ⟨_, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl, StateT.run_bind,
        StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendWithAdversaryCoinsImpl] at hz
      split_ifs at hz <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        simulateQ_pure, map_pure, mem_support_pure_iff] at hz <;> rcases hz with rfl
      · exact ⟨hep, hb⟩
      · exact ⟨by simp [GameState.afterSend, hep], hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl, StateT.run_bind,
        StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl] at hz
      cases hcr : s.base.canReceive P
      · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
      · cases hm : s.base.lastMsg <;> simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz <;> rcases hz with rfl
        · exact ⟨hep, hb⟩
        · exact ⟨by simp [GameState.afterReceive, hep], hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      by_cases h1 : decide (max (ep .A) (ep .B) ≤ t_corr) = true
      · have hall : s.base.allowCorr (t_corr + 2) = true := by
          simp only [GameState.allowCorr, ← hep, decide_eq_true_eq] at h1 ⊢
          omega
        simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
          simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl, StateT.run_get, hall,
          Bool.true_or, StateT.run_pure, pure_bind, map_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl, StateT.run_lift,
        simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, revealDhExposureImpl, StateT.run_bind,
        StateT.run_get, StateT.run_pure, pure_bind, map_pure, mem_support_pure_iff] at hz
      rcases hz with rfl; exact ⟨hep, hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      by_cases h1 : (!decide (t_corr + 2 ≤ ep P + 1)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
      · by_cases heq : (ep P + 1 == t_corr + 2) = true
        · have heq' : (s.base.epoch P + 1 != t_corr + 2) = false := by
            rw [← hep]
            simp only [bne_eq_false_iff_eq]
            simpa using heq
          simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, StateT.run_bind, StateT.run_lift,
            simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, revealDhOracleImpl, revealDhChallImpl, StateT.run_get, pure_bind,
            heq', Bool.or_false] at hz
          cases hcs : s.base.canSend P
          · simp only [hcs, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
              map_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
          · cases hb' : s.base.b <;> simp only [hcs, hb', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              StateT.run_bind, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_pure, map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
            · rcases hz with ⟨_, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
            · rcases hz with ⟨_, _, _, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
        · have hne : (s.base.epoch P + 1 == t_corr + 2) = false := by
            rw [← hep]
            exact Bool.eq_false_iff.mpr heq
          simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, StateT.run_bind, StateT.run_lift,
            simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
            StateT.run_get, pure_bind, hne, Bool.or_false] at hz
          cases hcs : s.base.canSend P <;> simp only [hcs, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
            StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure, map_bind, map_pure,
            mem_support_bind_iff, mem_support_pure_iff] at hz
          · rcases hz with rfl; exact ⟨hep, hb⟩
          · rcases hz with ⟨_, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
  · dsimp only at hep hb; rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
    · simp [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl, pcsPrngMidImpl, outer]
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind, hep]
      rw [show ({ s.base with b := false } : GameState _ _).canSend P = s.base.canSend P from rfl]
      by_cases h1 : decide (t_corr + 2 ≤ s.base.epoch P + 1) = true
      · simp only [h1, ↓reduceIte, Bool.or_true, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · have hne : (s.base.epoch P + 1 == t_corr + 2) = false := by
          simp only [beq_eq_false_iff_ne]
          simp at h1
          omega
        simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.or_false, StateT.run_bind, StateT.run_lift,
          simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
          StateT.run_get, pure_bind, hne]
        cases s.base.canSend P <;> simp [GameState.afterSend]
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind,
        simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendWithAdversaryCoinsImpl]
      rw [show ({ s.base with b := false } : GameState _ _).canSend P = s.base.canSend P from rfl,
        show decide (s.base.epoch P + 1 ≤ t_corr) = decide (s.base.epoch P + 1 + 2 ≤ t_corr + 2) by simp]
      split_ifs <;> simp [GameState.afterSend]
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind,
        simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl]
      rw [show ({ s.base with b := false } : GameState _ _).canReceive P = s.base.canReceive P from rfl]
      cases s.base.canReceive P <;> cases hlm : s.base.lastMsg <;> simp [hlm, GameState.afterReceive]
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind, hep]
      by_cases h1 : decide (max (s.base.epoch .A) (s.base.epoch .B) ≤ t_corr) = true
      · have hall : s.base.allowCorr (t_corr + 2) = true := by
          simp only [GameState.allowCorr, decide_eq_true_eq] at h1 ⊢
          omega
        simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
          simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl, StateT.run_get, hall,
          Bool.true_or, StateT.run_pure, pure_bind, map_pure]
        exact EvalDistEq.rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
    · simp [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl, pcsPrngMidImpl,
        outer, revealDhOracleImpl, revealDhExposureImpl]
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToRevealDhImpl,
        pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind, hep]
      rw [show ({ s.base with b := false } : GameState _ _).canSend P = s.base.canSend P from rfl]
      by_cases h1 : (!decide (t_corr + 2 ≤ s.base.epoch P + 1)) = true
      · simp only [h1, ↓reduceIte, Bool.or_true, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · by_cases heq : (s.base.epoch P + 1 == t_corr + 2) = true
        · have heq' : (s.base.epoch P + 1 != t_corr + 2) = false := by
            simp only [bne_eq_false_iff_eq]
            simpa using heq
          simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, Bool.or_false, StateT.run_bind,
            StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl, revealDhChallImpl,
            StateT.run_get, pure_bind, heq']
          cases s.base.canSend P
          · simp
          · cases b <;> simp [hb, bind_assoc, GameState.afterSend]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, heq, Bool.or_false, Bool.and_false,
            StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
            outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
            CryptoGames.CKA.sendImpl, StateT.run_get, pure_bind]
          cases s.base.canSend P <;> simp [GameState.afterSend]

omit [DecidableEq CKey] in
private theorem pcsPrfPrngHealBranch_false_eq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) :
    pcsPrfPrngHealBranch D K kdf prng t_corr false A =ᵈ pcsPrngMidBranch D K kdf prng t_corr false A := by
  unfold pcsPrfPrngHealBranch pcsPrngMidBranch
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun kr =>
    evalDistEq_simulateQ_run'_of_rel _ _ (fun s₁ s₂ => s₁ = s₂ ∧ s₂.cka.b = false)
      (fun t s₁ s₂ ⟨heq, hb⟩ k₁ k₂ hk => ?_) A ⟨rfl, rfl⟩
  subst heq; rcases t with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
  · simp only [QueryImpl.add_apply_inl, pcsPrngMidImpl]
    change ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s₁)) >>= (fun z => k₁ z.1 z.2) =ᵈ
      ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s₁)) >>= (fun z => k₂ z.1 z.2)
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.bind_right _ fun a => hk a s₁ s₁ ⟨rfl, hb⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl, pcsPrngMidImpl,
      StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> simp only [StateT.run_bind, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
    · exact hk none s₁ s₁ ⟨rfl, hb⟩
    · exact EvalDistEq.bind_right _ fun _ => hk _ _ _ ⟨rfl, by simpa [GameState.afterSend] using hb⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl, pcsPrngMidImpl,
      StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
    · exact hk none s₁ s₁ ⟨rfl, hb⟩
    · exact hk _ _ _ ⟨rfl, by simpa [GameState.afterSend] using hb⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl, pcsPrngMidImpl,
      StateT.run_bind, StateT.run_get, pure_bind]
    cases s₁.cka.canReceive P
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
      exact hk none s₁ s₁ ⟨rfl, hb⟩
    cases s₁.cka.lastMsg <;> simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_set, StateT.run_pure, pure_bind]
    · exact hk none s₁ s₁ ⟨rfl, hb⟩
    · exact hk _ _ _ ⟨rfl, by simpa [GameState.afterReceive] using hb⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl, pcsPrngMidImpl,
      StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> simp only [StateT.run_pure, pure_bind] <;> exact hk _ s₁ s₁ ⟨rfl, hb⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, pcsPrfPrngOracleImpl, pcsPrngMidImpl,
      StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
    exact hk _ s₁ s₁ ⟨rfl, hb⟩
  · simp only [QueryImpl.add_apply_inr, pcsPrfPrngOracleImpl, pcsPrngMidImpl, StateT.run_bind,
      StateT.run_get, pure_bind]
    by_cases h1 : (!(s₁.cka.canSend P) || !decide (t_corr + 2 ≤ s₁.cka.epoch P + 1)) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
      exact hk none s₁ s₁ ⟨rfl, hb⟩
    · simp only [h1, hb, Bool.false_eq_true, Bool.false_and, ↓reduceIte, StateT.run_bind,
        liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
      exact EvalDistEq.bind_right _ fun _ => hk _ _ _ ⟨rfl, by simpa [GameState.afterSend] using hb⟩

/-- Unified Hop 2 (`b = false` → `pcsPrngMidBranch true`, `b = true` → `pcsPrfPrngHealBranch true`). -/
private theorem prfPrngBranch_eq_target (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ) (b : Bool)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) :
    prfPrngBranch prng b (pcsPrngToPrngRed D K kdf t_corr A) =ᵈ
      (if b then pcsPrfPrngHealBranch D K kdf prng t_corr true A else pcsPrngMidBranch D K kdf prng t_corr true A) := by
  unfold prfPrngBranch pcsPrngToPrngRed
  let outer :
    QueryImpl (unifSpec + PRFPRNG.spec RState CKey OutKey) (StateT (PRFPRNG.GameState RState CKey OutKey) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (PRFPRNG.GameState RState CKey OutKey) ProbComp) +
      PRFPRNG.oracleImpl prng
  have hswap : (do
      let kr ← ($ᵗ RKey : ProbComp RKey)
      (simulateQ outer (liftProbTo ($ᵗ (HybridKey Sc) : ProbComp _) >>= fun k =>
        (simulateQ (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false))).run' { σ := prng.init kr, b }) =ᵈ
    (do
      let k ← ($ᵗ (HybridKey Sc) : ProbComp _)
      let kr ← ($ᵗ RKey : ProbComp RKey)
      (simulateQ
        (outer.mapStateTBase
          (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr)).flattenStateT A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, { σ := prng.init kr, b })) := by
    rw [bind_congr fun kr =>
      by simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, outer, simulateQ_stateT_liftProbTo,
          bind_map_left, map_bind]; exact bind_congr fun k => simulateQ_run'_flatten outer _ A _ _]
    exact evalDistEq_bind_swap ($ᵗ RKey : ProbComp RKey) ($ᵗ (HybridKey Sc) : ProbComp _) _
  refine hswap.trans ?_
  let tgtImpl :
    QueryImpl (unifSpec + PcsPrfPrngSpec Sc Pt RState OutKey) (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) :=
    if b then
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) +
        pcsPrfPrngOracleImpl D K kdf prng t_corr
    else pcsPrngMidImpl D K kdf prng t_corr true
  rw [show
    (if b then pcsPrfPrngHealBranch D K kdf prng t_corr true A else pcsPrngMidBranch D K kdf prng t_corr true A) =
      (do let k ← ($ᵗ (HybridKey Sc) : ProbComp _); let kr ← ($ᵗ RKey : ProbComp RKey)
          (simulateQ tgtImpl A).run'
            { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b, σ := prng.init kr }) by cases b <;> rfl]
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun kr => ?_
  let R : (GameState (HybridState Sc Pt) (HybridMsg Pt) × PRFPRNG.GameState RState CKey OutKey) →
    PcsPrfPrngState Sc Pt RState → Prop :=
    fun p t => t.cka = { p.1 with b := b } ∧ p.2.b = b ∧ p.2.prf = false ∧
      (t_corr + 2 ≤ max (p.1.epoch .A) (p.1.epoch .B) → p.2.corr = false) ∧
      ((b = false ∨ max (p.1.epoch .A) (p.1.epoch .B) < t_corr + 2) → p.2.σ = t.σ)
  refine evalDistEq_simulateQ_run'_of_rel _ _ R (fun q ⟨s, ps⟩ s₂ ⟨hcka, hb, hprf, hcorr, hσ⟩ k₁ k₂ hk => ?_) A
    ⟨rfl, rfl, rfl, fun h => by simp [CryptoGames.CKA.initState] at h, fun _ => rfl⟩
  dsimp only at hcka hb hprf hcorr hσ
  have hcanSend : ∀ P, s₂.cka.canSend P = s.canSend P := fun P => by rw [hcka]; rfl
  have hcanRecv : ∀ P, s₂.cka.canReceive P = s.canReceive P := fun P => by rw [hcka]; rfl
  have hep : s₂.cka.epoch = s.epoch := by rw [hcka]
  have hst : s₂.cka.st = s.st := by rw [hcka]
  have hlm : s₂.cka.lastMsg = s.lastMsg := by rw [hcka]
  have hb2 : s₂.cka.b = b := by rw [hcka]
  rcases q with u | (((((P | ⟨P, r⟩) | P) | ⟨⟩) | P) | P)
  · rw [show
      ((outer.mapStateTBase
        (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr)).flattenStateT (.inl u)).run (s, ps) =
        (query (spec := unifSpec) u : ProbComp _) >>=
          fun a => pure (a, (s, ps)) by simp [QueryImpl.flattenStateT_mapStateTBase_apply_run,
                                         pcsPrngToPrngImpl, outer],
      show (tgtImpl (.inl u)).run s₂ = (query (spec := unifSpec) u : ProbComp _) >>=
        fun a => pure (a, s₂) by cases b <;> rfl]
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.bind_right _ fun a => hk a (s, ps) s₂ ⟨hcka, hb, hprf, hcorr, hσ⟩
  · rw [show (tgtImpl (.inr (.inl (.inl (.inl (.inl (.inl P))))))).run s₂ =
      (pcsPrngMidImpl D K kdf prng t_corr true (.inr (.inl (.inl (.inl (.inl (.inl P))))))).run s₂ by cases b <;> rfl]
    simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl, pcsPrngMidImpl,
      StateT.run_bind, StateT.run_get, pure_bind, hcanSend, hep]
    by_cases h1 : (!(s.canSend P) || decide (t_corr + 2 ≤ s.epoch P + 1)) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure, pure_bind]
      exact hk none (s, ps) s₂ ⟨hcka, hb, hprf, hcorr, hσ⟩
    · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
      have hltS : s.epoch P + 1 < t_corr + 2 := by
        by_contra h
        simp [show t_corr + 2 ≤ s.epoch P + 1 by omega] at h1
      have hm := epoch_eq_max_of_canSend hcs
      have hlt1 := max_update_eq_of_le (epoch := s.epoch) (P := P) (n := s.epoch P + 1) (by omega) hltS
      have hσEq : ps.σ = s₂.σ := hσ (Or.inr (by omega))
      simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, liftM_stateT_run,
        StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, outer,
        simulateQ_stateT_liftProbTo, bind_map_left, simulateQ_query_apply, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, PRFPRNG.oracleImpl, PRFPRNG.processImpl, StateT.run_get, hprf,
        PRFPRNG.samIfNec, map_bind, map_pure, hst, hσEq]
      exact EvalDistEq.bind_right _ fun _ =>
        hk _ _ _
          ⟨by simp [GameState.afterSend, hcka], hb, rfl, fun hge =>
               by dsimp only [GameState.afterSend] at hge; omega, fun _ => rfl⟩
  · rw [show (tgtImpl (.inr (.inl (.inl (.inl (.inl (.inr ⟨P, r⟩))))))).run s₂ =
      (pcsPrngMidImpl D K kdf prng t_corr true
        (.inr (.inl (.inl (.inl (.inl (.inr ⟨P, r⟩))))))).run s₂ by cases b <;> rfl]
    simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl, pcsPrngMidImpl,
      StateT.run_bind, StateT.run_get, pure_bind, hcanSend, hep]
    by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 ≤ t_corr)) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure, pure_bind]
      exact hk none (s, ps) s₂ ⟨hcka, hb, hprf, hcorr, hσ⟩
    · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
      have hle : s.epoch P + 1 ≤ t_corr := by
        by_contra h
        simp [h] at h1
      have hm := epoch_eq_max_of_canSend hcs
      have hlt1 :=
        max_update_eq_of_le (epoch := s.epoch) (P := P) (n := s.epoch P + 1) (b := t_corr + 2) (by omega) (by omega)
      have hσEq : ps.σ = s₂.σ := hσ (Or.inr (by omega))
      simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, liftM_stateT_run,
        StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        PRFPRNG.oracleImpl, PRFPRNG.processImpl, StateT.run_get, hprf, PRFPRNG.samIfNec, map_pure, hst,
        hσEq]
      exact hk _ _ _
        ⟨by simp [GameState.afterSend, hcka], hb, rfl, fun hge =>
             by dsimp only [GameState.afterSend] at hge; omega, fun _ => rfl⟩
  · rw [show (tgtImpl (.inr (.inl (.inl (.inl (.inr P)))))).run s₂ =
      (pcsPrngMidImpl D K kdf prng t_corr true (.inr (.inl (.inl (.inl (.inr P)))))).run s₂ by cases b <;> rfl]
    simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl, pcsPrngMidImpl,
      StateT.run_bind, StateT.run_get, pure_bind, hcanRecv, hlm]
    cases hcr : s.canReceive P
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure, pure_bind]
      exact hk none (s, ps) s₂ ⟨hcka, hb, hprf, hcorr, hσ⟩
    cases hm : s.lastMsg
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure, pure_bind]
      exact hk none (s, ps) s₂ ⟨hcka, hb, hprf, hcorr, hσ⟩
    · rename_i T
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, pure_bind, simulateQ_pure, map_pure, hst]
      have hmeq := max_afterReceive_eq (γ := ((hybridCkaScheme D K kdf).receive (s.st P) T).1) hcr
      exact hk (some ()) _ _
        ⟨by simp [GameState.afterReceive, hcka], hb, hprf, fun hge => hcorr (hmeq ▸ hge), fun h =>
             hσ (by rcases h with h | h <;> [exact Or.inl h; exact Or.inr (hmeq ▸ h)])⟩
  · rw [show (tgtImpl (.inr (.inl (.inl (.inr ()))))).run s₂ =
      (pcsPrngMidImpl D K kdf prng t_corr true (.inr (.inl (.inl (.inr ()))))).run s₂ by cases b <;> rfl]
    simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl, pcsPrngMidImpl,
      StateT.run_bind, StateT.run_get, pure_bind, hep, hst]
    by_cases h1 : decide (max (s.epoch .A) (s.epoch .B) ≤ t_corr) = true
    · have hlt : max (s.epoch .A) (s.epoch .B) < t_corr + 2 := by
        simp only [decide_eq_true_eq] at h1
        omega
      have hσEq : ps.σ = s₂.σ := hσ (Or.inr hlt)
      simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
        pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
        QueryImpl.add_apply_inr, PRFPRNG.oracleImpl, PRFPRNG.corrImpl, StateT.run_get, hprf,
        Bool.false_eq_true, map_pure, hσEq]
      exact hk _ _ s₂ ⟨hcka, hb, rfl, fun hge => by dsimp only at hge; omega, fun _ => rfl⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure, pure_bind]
      exact hk none (s, ps) s₂ ⟨hcka, hb, hprf, hcorr, hσ⟩
  · rw [show (tgtImpl (.inr (.inl (.inr P)))).run s₂ =
      (pcsPrngMidImpl D K kdf prng t_corr true (.inr (.inl (.inr P)))).run s₂ by cases b <;> rfl]
    simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl, pcsPrngMidImpl,
      StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, simulateQ_pure, map_pure, hst]
    exact hk _ (s, ps) s₂ ⟨hcka, hb, hprf, hcorr, hσ⟩
  · by_cases h1 : (!(s.canSend P) || !decide (t_corr + 2 ≤ s.epoch P + 1)) = true
    · rw [show
        ((outer.mapStateTBase
          (pcsPrngToPrngImpl (RState := RState) (OutKey := OutKey) D K kdf t_corr)).flattenStateT
            (.inr (.inr P))).run (s, ps) = pure (none, (s, ps)) by
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl, StateT.run_bind,
            StateT.run_get, pure_bind, h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure],
        show (tgtImpl (.inr (.inr P))).run s₂ = pure (none, s₂) by
          cases b <;> simp only [tgtImpl, ↓reduceIte, Bool.false_eq_true, QueryImpl.add_apply_inr,
            pcsPrfPrngOracleImpl, pcsPrngMidImpl, StateT.run_bind, StateT.run_get, pure_bind, hcanSend,
            hep, h1, StateT.run_pure]]
      simp only [pure_bind]
      exact hk none (s, ps) s₂ ⟨hcka, hb, hprf, hcorr, hσ⟩
    · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
      have hgeS : t_corr + 2 ≤ s.epoch P + 1 := by
        by_contra h
        simp [h] at h1
      have hm := epoch_eq_max_of_canSend hcs
      have hge' := max_update_self_ge (epoch := s.epoch) (P := P) (n := s.epoch P + 1)
      by_cases heq : (s.epoch P + 1 == t_corr + 2) = true
      · cases b
        · have hσEq : ps.σ = s₂.σ := hσ (Or.inl rfl)
          simp only [tgtImpl, Bool.false_eq_true, ↓reduceIte,
            QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl, pcsPrngMidImpl,
            StateT.run_bind, StateT.run_get, pure_bind, hcanSend, hep, h1, heq, Bool.true_and,
            StateT.run_lift, liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc,
            simulateQ_bind, simulateQ_pure, outer, simulateQ_stateT_liftProbTo, bind_map_left,
            simulateQ_query_apply, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, PRFPRNG.oracleImpl,
            PRFPRNG.challPrngImpl, PRFPRNG.samIfNec, Bool.not_true, Bool.and_false, hprf, Bool.false_or,
            hb, map_bind, map_pure, hst, hσEq]
          exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
            hk _ _ _ ⟨by simp [GameState.afterSend, hcka], rfl, rfl, fun _ => rfl, fun _ => rfl⟩
        · simp only [tgtImpl, ↓reduceIte, QueryImpl.flattenStateT_mapStateTBase_apply_run,
            pcsPrngToPrngImpl, QueryImpl.add_apply_inr, pcsPrfPrngOracleImpl, StateT.run_bind,
            StateT.run_get, pure_bind, hcanSend, hep, h1, Bool.false_eq_true, heq, StateT.run_lift,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc, simulateQ_bind,
            simulateQ_pure, outer, simulateQ_stateT_liftProbTo, bind_map_left, simulateQ_query_apply,
            QueryImpl.add_apply_inl, PRFPRNG.oracleImpl, PRFPRNG.challPrngImpl, PRFPRNG.samIfNec,
            Bool.not_true, Bool.and_false, hprf, Bool.false_or, hb, hb2, map_bind, map_pure, hst]
          refine EvalDistEq.bind_right _ fun _ => EvalDistEq.trans ?_ (evalDistEq_bind_const_sample (α := CKey) _)
          exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
            hk _ _ _
              ⟨by simp [GameState.afterSend, hcka], rfl, rfl, fun _ => rfl, fun h =>
                   h.elim (by simp) (fun h => by dsimp only [GameState.afterSend] at h; omega)⟩
      · have hne : s.epoch P + 1 ≠ t_corr + 2 := by
          intro h
          simp [h] at heq
        have hcf : ps.corr = false := hcorr (by omega)
        cases b
        · have hσEq : ps.σ = s₂.σ := hσ (Or.inl rfl)
          simp only [tgtImpl, Bool.false_eq_true, ↓reduceIte,
            QueryImpl.flattenStateT_mapStateTBase_apply_run, pcsPrngToPrngImpl, pcsPrngMidImpl,
            StateT.run_bind, StateT.run_get, pure_bind, hcanSend, hep, h1, heq, Bool.true_and,
            StateT.run_lift, liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc,
            simulateQ_bind, simulateQ_pure, outer, simulateQ_stateT_liftProbTo, bind_map_left,
            simulateQ_query_apply, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, PRFPRNG.oracleImpl,
            PRFPRNG.challPrngImpl, PRFPRNG.samIfNec, hcf, Bool.false_and, hprf, Bool.false_or, hb,
            map_bind, map_pure, hst, hσEq]
          exact EvalDistEq.bind_right _ fun _ =>
            hk _ _ _ ⟨by simp [GameState.afterSend, hcka], rfl, rfl, fun _ => rfl, fun _ => rfl⟩
        · simp only [tgtImpl, ↓reduceIte, QueryImpl.flattenStateT_mapStateTBase_apply_run,
            pcsPrngToPrngImpl, QueryImpl.add_apply_inr, pcsPrfPrngOracleImpl, StateT.run_bind,
            StateT.run_get, pure_bind, hcanSend, hep, h1, Bool.false_eq_true, heq, StateT.run_lift,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc, simulateQ_bind,
            simulateQ_pure, outer, simulateQ_stateT_liftProbTo, bind_map_left, simulateQ_query_apply,
            QueryImpl.add_apply_inl, PRFPRNG.oracleImpl, PRFPRNG.challPrngImpl, PRFPRNG.samIfNec, hcf,
            Bool.false_and, hprf, Bool.false_or, hb, hb2, map_bind, map_pure, hst]
          exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
            hk _ _ _
              ⟨by simp [GameState.afterSend, hcka], rfl, rfl, fun _ => rfl, fun h =>
                   h.elim (by simp) (fun h => by dsimp only [GameState.afterSend] at h; omega)⟩

/-- **Multi-Step `PRFPRNG` Post-Compromise Healing Theorem Under Broken Classical DH.** -/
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
      (prfPrngBranch_eq_target D K kdf prng t_corr true A).evalDist_eq,
      (prfPrngBranch_eq_target D K kdf prng t_corr false A).evalDist_eq]
    rfl
  have h1Eq : 𝒟[pcsPrngMidBranch D K kdf prng t_corr true A].boolDist
      𝒟[pcsPrfPrngHealBranch D K kdf prng t_corr false A] =
      revealDhAdvantage D K kdf 1 (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A) := by
    rw [revealDhAdvantage_eq_boolDist,
      (revealDhBranch_pcsPrngToRevealDh_eq D K kdf prng t_corr true A).evalDist_eq,
      (revealDhBranch_pcsPrngToRevealDh_eq D K kdf prng t_corr false A).evalDist_eq,
      (pcsPrfPrngHealBranch_false_eq D K kdf prng t_corr A).evalDist_eq]
  rw [h2, h1Eq] at htri
  calc _ ≤ _ + revealDhAdvantage D K kdf 1 (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A) := htri
    _ ≤ _ + _ := add_le_add le_rfl (revealDhAdvantage_le_pq D K kdf δ_mlkem hCorr (t_corr + 2) _)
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

/-! ## 3. Receiver-Side Root-Key Healing Agreement -/

section ReceiverAgreement

variable {Sc Pt CKey RKey OutKey : Type} [Zero Pt] [DecidableEq RKey] [DecidableEq OutKey]
  [DecidableEq CKey] [SampleableType Sc]

/-- **Receiver-Side Healed Root-Key Agreement.** -/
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
