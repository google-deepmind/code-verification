/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import AllGameQueries, AnswersInSInvQ, GuardedQueriesWithin, WireQueriesWithin, compQFit appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.Simulation  -- proof-setup: allow-public-import Coup and liftImpl appear in exported coupling support theorems
public import Computational.Proofs.WordRAM.Compile.StatefulChal  -- proof-setup: allow-public-import implA appears in exported coupling support theorems
public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import capChalS appears in exported support theorems
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import capChal appears in exported support theorems
public import Computational.Proofs.WordRAM.Session.FsAssembly  -- proof-setup: allow-public-import fsPadIface and fsPadSurj appear in exported AnswersInSInvQ theorems
public import Computational.Proofs.WordRAM.Session.FsQueryCaps  -- proof-setup: allow-public-import wBase, wOp, liftC_queries_* used in query-bound helpers
public import Computational.Proofs.WordRAM.Session.FsReSamp  -- proof-setup: allow-public-import fsCoinPadIfaceR appears in exported coin AnswersInSInvQ theorem
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import ImplWFit appears in exported AnswersInSInvQ theorems
public import Computational.Proofs.WordRAM.Session.WireTransport  -- proof-setup: allow-public-import evalRAMPhase_transport appears in exported phase-transport helper
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Session.LiftCompilePad

/-!
# Shared Word-RAM Congruence, Coupling-Support & Capped-Challenger Lemmas (`AutoSessRestCongr`)

**Not trusted.** Deduplicates the core coupling-support (`coup_support_of_implA_q`),
capped-challenger support (`support_capChalS_of_queryBound`, `support_capChal_of_queryBound`),
lifted query-bound (`liftC_advCls_comp_queryBound`, `liftC_coinCls_comp_queryBound`),
`AnswersInSInvQ` (`answersInSInvQ_fsCapChalS`, `answersInSInvQ_fsCapChal_coin`), and phase-coupling
extraction helpers shared across `FsCongrInst` and `FsCongrDsl`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoVerification.E2E.RAM (SessPrimArgs advCls advDflt coinCls coinDflt)
open MainSecurity (BitCodec RAMMacros RAMSnapshot capDec evalRAMPhase unifBridge)
open ReductionDsl (Comp Env Iface Ops Sig Ty atomicSig)
open SessionPrim (SessPrimQuery sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed liftC withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb sessDomIn)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ
  GuardedQueriesWithin WireQueriesWithin answersInSInvQ_comp_wireBridge compQFit
  simulateQ_ansGuard_run_qinv wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp wireBridge wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Compile.ReSampDist (eval_reSampC)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA unguard
  unguard_compose)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovAdv fsPadIface fsPadSurj)
open Computational.Proofs.WordRAM.Session.FsQueryCaps (liftC_queries_base_eq
  liftC_queries_op_le_cost wBase wOp)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsCoinPadIfaceR)
open Computational.Proofs.WordRAM.Session.MapsCongr (ImplWFit)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso evalRAMPhase_transport)

namespace Computational.Proofs.WordRAM.Session.AutoSessRestCongr

theorem allGameQueries_and {ι : Type} {G : OracleSpec ι} {Q₁ Q₂ : G.Domain → Prop}
    {α : Type} {X : OracleComp (unifSpec + G) α}
    (h1 : AllGameQueries Q₁ X) (h2 : AllGameQueries Q₂ X) :
    AllGameQueries (fun t => Q₁ t ∧ Q₂ t) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind qy _ ih =>
    rcases qy with u | t
    · exact fun v => ih v (h1 v) (h2 v)
    · exact ⟨⟨h1.1, h2.1⟩, fun v => ih v (h1.2 v) (h2.2 v)⟩

theorem comp_queries_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    cm.queries (fun _ => 0) (fun _ => 0) = 0 := by
  induction cm <;> simp [Comp.queries, *]

theorem wireQueriesWithin_map_iff {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {α β : Type} (f : α → β)
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {wt : I.Tag → ℕ}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ rem : ℕ, WireQueriesWithin I Q wt (f <$> oa) rem ↔ WireQueriesWithin I Q wt oa rem := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; simp [WireQueriesWithin]
  | query_bind q mx ih =>
    intro rem
    rcases q with u | ⟨g, x⟩
    · simp only [map_bind, WireQueriesWithin, construct_query_bind]
      exact forall_congr' fun v => ih v rem
    · simp only [map_bind, WireQueriesWithin, construct_query_bind]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun y => ih y _

theorem guardedQueriesWithin_map {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {wt : I.Tag → ℕ}
    {α β : Type} (f : α → β) (Z : OracleComp (unifSpec + wireSpec I) α) (rem : ℕ)
    (h : GuardedQueriesWithin I A Q wt rem Z) :
    GuardedQueriesWithin I A Q wt rem (f <$> Z) := by
  unfold GuardedQueriesWithin at h ⊢
  rw [simulateQ_map, OptionT.run_map]
  exact (wireQueriesWithin_map_iff (Option.map f) _ rem).mpr h

theorem mem_support_of_simulateQ_state {ι ι' : Type} {sp : OracleSpec ι} {sp' : OracleSpec ι'}
    {σ α : Type} (impl : QueryImpl sp (StateT σ (OracleComp sp'))) (Z : OracleComp sp α) :
    ∀ (s : σ) (p : α × σ), p ∈ support ((simulateQ impl Z).run s) → p.1 ∈ support Z := by
  induction Z using OracleComp.inductionOn with
  | pure a =>
    intro s p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp ⊢
    exact congrArg Prod.fst hp
  | query_bind i mx ih =>
    intro s p hp
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, mem_support_bind_iff] at hp
    obtain ⟨⟨u, s₁⟩, _, hp'⟩ := hp
    rw [mem_support_bind_iff]
    exact ⟨u, by simp, ih u s₁ p hp'⟩

open Classical in
theorem coup_support_of_implA_q {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → ℕ) (rem : ℕ)
    {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec')))
    (Inv : ℕ → σ → Prop) (hA : AnswersInSInvQ impl Q wt A Inv)
    {α β : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α}
    {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (hQY : GuardedQueriesWithin I A Q wt rem Y)
    {s : σ} (hs : Inv rem s)
    {p : α × σ} (hp : p ∈ support ((simulateQ impl X).run s)) :
    ∃ y : β, y ∈ gsupp I A Y ∧ (y, p.2) ∈ support ((simulateQ impl Y).run s) ∧ Rel p.1 y := by
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  obtain ⟨J₀, hJ1, hJ2, hJR⟩ := hC
  have h1 : Option.map Prod.fst <$> J₀.run = some <$> simulateQ (implA I A) X := by
    have h := congrArg OptionT.run hJ1
    rw [OptionT.run_map, OptionT.run_lift] at h
    rw [h]; simp [map_eq_bind_pure_comp]
  have h2 : Option.map Prod.snd <$> J₀.run = some <$> simulateQ (implA I A) Y := by
    have h := congrArg OptionT.run hJ2
    rw [OptionT.run_map, OptionT.run_lift] at h
    rw [h]; simp [map_eq_bind_pure_comp]
  let keep : Option (α × β) → Option (α × β)
    | some xy => if Rel xy.1 xy.2 then some xy else none
    | none => none
  have hJ0_keep : keep <$> J₀.run = J₀.run := by
    rw [map_eq_bind_pure_comp]
    refine (bind_congr_of_forall_mem_support J₀.run fun o ho => ?_).trans (bind_pure J₀.run)
    rcases o with _ | xy
    · exfalso
      have hnone : (none : Option β) ∈ support (Option.map Prod.snd <$> J₀.run) := by
        rw [support_map, Set.mem_image]; exact ⟨none, ho, rfl⟩
      rw [h2, support_map, Set.mem_image] at hnone
      obtain ⟨_, -, hc⟩ := hnone; cases hc
    · simp [keep, hJR xy ho]
  let J₁ : OracleComp (unifSpec + wireSpec I) (Option (α × β)) :=
    Option.join <$> (simulateQ (unguard I A) J₀.run).run
  have hJoinMap : ∀ {γ₁ γ₂ : Type} (f : γ₁ → γ₂)
      (Z : OracleComp (unifSpec + Computational.Proofs.WordRAM.Compile.StatefulChal.wireSpecA I A)
        (Option γ₁)),
      Option.join <$> (simulateQ (unguard I A) (Option.map f <$> Z)).run =
        Option.map f <$> (Option.join <$> (simulateQ (unguard I A) Z).run) := by
    intro γ₁ γ₂ f Z
    rw [simulateQ_map, OptionT.run_map, Functor.map_map, Functor.map_map]
    refine congrArg (· <$> (simulateQ (unguard I A) Z).run) (funext fun oo => ?_)
    rcases oo with _ | (_ | _) <;> rfl
  have hJoinSome : ∀ {γ : Type} (Z : OracleComp (unifSpec + wireSpec I) γ),
      Option.join <$> (simulateQ (unguard I A) (some <$> simulateQ (implA I A) Z)).run =
        (simulateQ (ansGuard I A) Z).run := by
    intro γ Z
    rw [simulateQ_map, OptionT.run_map, Functor.map_map]
    have hcomp : (fun a : Option γ => (Option.map some a).join) = id := by
      funext o; cases o <;> rfl
    rw [hcomp, id_map]
    exact congrArg OptionT.run (by rw [← QueryImpl.simulateQ_compose, unguard_compose A])
  have hJ1_fst : Option.map Prod.fst <$> J₁ = (simulateQ (ansGuard I A) X).run := by
    dsimp only [J₁]; rw [← hJoinMap, h1, hJoinSome]
  have hJ1_snd : Option.map Prod.snd <$> J₁ = (simulateQ (ansGuard I A) Y).run := by
    dsimp only [J₁]; rw [← hJoinMap, h2, hJoinSome]
  have hJ1_keep : keep <$> J₁ = J₁ := by
    dsimp only [J₁]
    conv_rhs => rw [← hJ0_keep]
    rw [simulateQ_map, OptionT.run_map, Functor.map_map, Functor.map_map]
    refine congrArg (· <$> (simulateQ (unguard I A) J₀.run).run) (funext fun oo => ?_)
    rcases oo with _ | (_ | xy) <;> simp [Option.join, keep]
  have hWJ1 : WireQueriesWithin I Q wt J₁ rem := by
    refine (wireQueriesWithin_map_iff (Option.map Prod.snd) J₁ rem).mp ?_
    rw [hJ1_snd]; exact hQY
  have hQX : GuardedQueriesWithin I A Q wt rem X := by
    unfold GuardedQueriesWithin
    rw [← hJ1_fst]
    exact (wireQueriesWithin_map_iff (Option.map Prod.fst) J₁ rem).mpr hWJ1
  have hSimX := simulateQ_ansGuard_run_qinv impl Q wt A Inv hA X hQX s hs
  have hSimY := simulateQ_ansGuard_run_qinv impl Q wt A Inv hA Y hQY s hs
  rw [← hJ1_fst, simulateQ_map, StateT.run_map] at hSimX
  rw [← hJ1_snd, simulateQ_map, StateT.run_map] at hSimY
  have hpX : (some p.1, p.2) ∈
      support ((fun q : Option (α × β) × σ => (q.1.map Prod.fst, q.2)) <$>
        (simulateQ impl J₁).run s) := by
    rw [hSimX, support_map, Set.mem_image]; exact ⟨p, hp, rfl⟩
  rw [support_map, Set.mem_image] at hpX
  obtain ⟨⟨o, s'⟩, hoJ1, hoeq⟩ := hpX
  rcases o with _ | ⟨x', y⟩
  · cases hoeq
  · simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at hoeq
    obtain ⟨rfl, rfl⟩ := hoeq
    have hRel : Rel p.1 y := by
      have hk : (some (p.1, y), p.2) ∈ support ((simulateQ impl (keep <$> J₁)).run s) := by
        rwa [hJ1_keep]
      rw [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hk
      obtain ⟨⟨o', _⟩, -, hk'⟩ := hk
      rcases o' with _ | xy
      · simp [keep] at hk'
      · simp only [keep, Prod.mk.injEq] at hk'
        split_ifs at hk' with hR
        · obtain ⟨hxy, -⟩ := hk'; cases hxy; exact hR
        · cases hk'.1
    have hySim : (some y, p.2) ∈ support ((fun q => (some q.1, q.2)) <$> (simulateQ impl Y).run s) := by
      rw [← hSimY, support_map, Set.mem_image]
      exact ⟨(some (p.1, y), p.2), hoJ1, rfl⟩
    have hyGsupp : y ∈ gsupp I A Y :=
      mem_support_of_simulateQ_state impl (simulateQ (ansGuard I A) Y).run s (some y, p.2)
        (by
          rw [← hJ1_snd, simulateQ_map, StateT.run_map, support_map, Set.mem_image]
          exact ⟨(some (p.1, y), p.2), hoJ1, rfl⟩)
    rw [support_map, Set.mem_image] at hySim
    obtain ⟨⟨y', s''⟩, hy', hyeq⟩ := hySim
    simp only [Prod.mk.injEq, Option.some.injEq] at hyeq
    obtain ⟨rfl, rfl⟩ := hyeq
    exact ⟨y', hyGsupp, hy', hRel⟩

theorem support_capChalS_of_queryBound {ι : Type} {T : OracleSpec ι} {k : ℕ}
    (ps : Fin k → ι → Bool) (d : (i : ι) → T i) {σ α : Type}
    (impl : QueryImpl T (StateT σ ProbComp)) (Z : OracleComp T α) :
    ∀ (m b : Fin k → ℕ) (s : σ),
      (∀ j, IsQueryBoundP Z (fun i => ps j i = true) (m j)) →
      (∀ j, m j ≤ b j) →
      ∀ p ∈ support ((simulateQ (capChalS ps d impl) Z).run (b, s)),
        (p.1, p.2.2) ∈ support ((simulateQ impl Z).run s) ∧ ∀ j, b j - m j ≤ p.2.1 j := by
  induction Z using OracleComp.inductionOn with
  | pure a =>
    intro m b s _ _ p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp ⊢
    subst hp
    exact ⟨rfl, fun j => Nat.sub_le (b j) (m j)⟩
  | query_bind i mx ih =>
    intro m b s hQB hmb p hp
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query] at hp
    have hnb : ¬ ∃ j, ps j i = true ∧ b j = 0 := by
      rintro ⟨j, hj, hb0⟩
      have h1 := ((isQueryBoundP_query_bind_iff _ i mx (m j)).1 (hQB j)).1
      rcases h1 with hn | hpos
      · exact hn hj
      · have := hmb j; omega
    change p ∈ support ((if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, (b, s))
      else (fun q => (q.1, (capDec ps i b, q.2))) <$> (impl i).run s) >>=
        fun q => (simulateQ (capChalS ps d impl) (mx q.1)).run q.2) at hp
    simp only [hnb, ↓reduceIte, bind_map_left, mem_support_bind_iff] at hp
    obtain ⟨⟨u, s₁⟩, hu, hp'⟩ := hp
    let m' : Fin k → ℕ := fun j => if ps j i = true then m j - 1 else m j
    have hQBm' : ∀ j, IsQueryBoundP (mx u) (fun i' => ps j i' = true) (m' j) := fun j => by
      have h2 := ((isQueryBoundP_query_bind_iff _ i mx (m j)).1 (hQB j)).2 u
      dsimp only [m']
      by_cases hj : ps j i = true <;> simp [hj] at h2 ⊢ <;> exact h2
    have hmb' : ∀ j, m' j ≤ capDec ps i b j := fun j => by
      dsimp only [m', capDec]
      have := hmb j
      by_cases hj : ps j i = true <;> simp [hj] <;> omega
    obtain ⟨hsupp, hrem⟩ := ih u m' (capDec ps i b) s₁ hQBm' hmb' p hp'
    refine ⟨?_, fun j => ?_⟩
    · rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, mem_support_bind_iff]
      exact ⟨(u, s₁), hu, hsupp⟩
    · have hr := hrem j
      have hm_le := hmb j
      dsimp only [m', capDec] at hr
      by_cases hj : ps j i = true
      · have h1 := ((isQueryBoundP_query_bind_iff _ i mx (m j)).1 (hQB j)).1
        rcases h1 with hn | hpos
        · exact absurd hj hn
        · simp only [hj, ↓reduceIte] at hr; omega
      · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hr; omega

theorem support_capChal_of_queryBound {ι : Type} {T : OracleSpec ι} {k : ℕ}
    (ps : Fin k → ι → Bool) (d : (i : ι) → T i) {α : Type}
    (impl : QueryImpl T ProbComp) (Z : OracleComp T α)
    (m b : Fin k → ℕ)
    (hQB : ∀ j, IsQueryBoundP Z (fun i => ps j i = true) (m j))
    (hmb : ∀ j, m j ≤ b j)
    (p : α × (Fin k → ℕ))
    (hp : p ∈ support ((simulateQ (capChal ps d impl) Z).run b)) :
    p.1 ∈ support (simulateQ impl Z) ∧ ∀ j, b j - m j ≤ p.2 j := by
  let implS : QueryImpl T (StateT Unit ProbComp) := QueryImpl.mk fun i _ => (·, ()) <$> impl i
  have hrunS : ∀ {β} (W : OracleComp T β) (b' : Fin k → ℕ),
      (simulateQ (capChalS ps d implS) W).run (b', ()) =
        (fun q => (q.1, (q.2, ()))) <$> (simulateQ (capChal ps d impl) W).run b' := by
    intro β W
    induction W using OracleComp.inductionOn with
    | pure a => intro b'; simp [simulateQ_pure, StateT.run_pure]
    | query_bind i mx ih =>
      intro b'
      rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind,
        simulateQ_spec_query, simulateQ_spec_query, map_bind]
      change (if ∃ j, ps j i = true ∧ b' j = 0 then pure (d i, (b', ()))
        else (fun q => (q.1, (capDec ps i b', q.2))) <$> ((·, ()) <$> impl i)) >>= _ =
        (if ∃ j, ps j i = true ∧ b' j = 0 then pure (d i, b')
          else (fun u => (u, capDec ps i b')) <$> impl i) >>= _
      split_ifs
      · simp [ih]
      · rw [Functor.map_map, bind_map_left, bind_map_left]; exact bind_congr fun u => ih u _
  have hrunPlain : ∀ {β} (W : OracleComp T β),
      (simulateQ implS W).run () = (·, ()) <$> simulateQ impl W := by
    intro β W
    induction W using OracleComp.inductionOn with
    | pure a => simp [simulateQ_pure, StateT.run_pure]
    | query_bind i mx ih =>
      rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
        simulateQ_spec_query, map_bind]
      change ((·, ()) <$> impl i) >>= _ = _
      rw [bind_map_left]; exact bind_congr fun u => ih u
  have hpS : (p.1, (p.2, ())) ∈ support ((simulateQ (capChalS ps d implS) Z).run (b, ())) := by
    rw [hrunS, support_map, Set.mem_image]; exact ⟨p, hp, rfl⟩
  obtain ⟨hs, hr⟩ := support_capChalS_of_queryBound ps d implS Z m b () hQB hmb _ hpS
  rw [hrunPlain, support_map, Set.mem_image] at hs
  obtain ⟨a, ha, heq⟩ := hs
  cases Prod.mk.inj heq |>.1
  exact ⟨ha, hr⟩

theorem liftC_advCls_comp_queryBound {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (htbl : ∀ o (hs : (tbl o).isSome = true) x,
      advCls ℓ Pt ιW 0 (((tbl o).get hs).q x) = false)
    (hIU : ∀ n, I.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    ∀ j : Fin 2, IsQueryBoundP
      ((liftC I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) c).eval ρ)
      (fun i => advCls ℓ Pt ιW j i = true)
      (![c.queries (fun _ => 1) (fun _ => 0), c.cost] j) := by
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  have hfwd : ∀ (j : Fin 2) (n : ℕ),
      IsQueryBoundP ((withOpQ I Emb tbl (noStbl I)).fwdU n)
        (fun i => advCls ℓ Pt ιW j i = true) 0 := by
    intro j n
    show IsQueryBoundP (simulateQ Emb.impl (I.fwdU n)) _ 0
    rw [hIU n, simulateQ_query]
    change IsQueryBoundP (liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl n)) >>= pure) _ 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by fin_cases j <;> simp [advCls]), fun _ => isQueryBoundP_pure _ _ _⟩
  intro j
  fin_cases j
  · have hw0 : ∀ g' x', advCls ℓ Pt ιW 0 ((withOpQ I Emb tbl (noStbl I)).enc g' x') = true →
        1 ≤ wBase I Emb tbl (noStbl I) (fun _ => 1) g' := by
      rintro (⟨o, hs⟩ | ⟨s, hs⟩ | g) x' hp
      · change advCls ℓ Pt ιW 0 (((tbl o).get hs).q x') = true at hp
        rw [htbl o hs x'] at hp; cases hp
      · cases hs
      · simp
    have hb := Comp.queryBound_eval (fun i => advCls ℓ Pt ιW 0 i = true)
      (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) hw0 (hfwd 0)
      (liftC I Emb tbl (noStbl I) c) ρ
    exact hb.mono (Nat.le_of_eq (liftC_queries_base_eq I Emb tbl (fun _ => 1) c))
  · have hw1 : ∀ g' x', advCls ℓ Pt ιW 1 ((withOpQ I Emb tbl (noStbl I)).enc g' x') = true →
        1 ≤ wOp I Emb tbl (noStbl I) g' := by
      rintro (⟨o, hs⟩ | ⟨s, hs⟩ | g) x' hp
      · simp
      · cases hs
      · change advCls ℓ Pt ιW 1 (Emb.emb (I.enc g x')) = true at hp
        rcases h : I.enc g x' with n | t <;> simp [h, Emb, TEmbed.mid, advCls] at hp
    have hb := Comp.queryBound_eval (fun i => advCls ℓ Pt ιW 1 i = true)
      (wOp I Emb tbl (noStbl I)) (fun _ => 0) hw1 (hfwd 1)
      (liftC I Emb tbl (noStbl I) c) ρ
    exact hb.mono (liftC_queries_op_le_cost I Emb tbl hc1 c)

theorem liftC_coinCls_comp_queryBound {ℓ : ℕ} {Pt : Type}
    {S : Sig} {O : Ops S} {I : Iface S unifSpec}
    (hEmpty : I.Tag → False)
    (tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (hIU : ∀ n, I.fwdU n = (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    ∀ j : Fin 1, IsQueryBoundP
      ((liftC I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) c).eval ρ)
      (fun i => coinCls ℓ Pt j i = true)
      (![c.cost] j) := by
  let Emb := coinEmb (sessPrimSpec ℓ Pt)
  have hfwd : ∀ n : ℕ,
      IsQueryBoundP ((withOpQ I Emb tbl (noStbl I)).fwdU n)
        (fun i => coinCls ℓ Pt 0 i = true) 0 := by
    intro n
    show IsQueryBoundP (simulateQ Emb.impl (I.fwdU n)) _ 0
    rw [hIU n, simulateQ_query]
    change IsQueryBoundP (liftM ((unifSpec + sessPrimSpec ℓ Pt).query (.inl n)) >>= pure) _ 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp [coinCls]), fun _ => isQueryBoundP_pure _ _ _⟩
  intro j; fin_cases j
  have hw0 : ∀ g' x', coinCls ℓ Pt 0 ((withOpQ I Emb tbl (noStbl I)).enc g' x') = true →
      1 ≤ wOp I Emb tbl (noStbl I) g' := by
    rintro (⟨o, hs⟩ | ⟨s, hs⟩ | g) x' _
    · simp
    · cases hs
    · exact (hEmpty g).elim
  have hb := Comp.queryBound_eval (fun i => coinCls ℓ Pt 0 i = true)
    (wOp I Emb tbl (noStbl I)) (fun _ => 0) hw0 hfwd
    (liftC I Emb tbl (noStbl I) c) ρ
  exact hb.mono (liftC_queries_op_le_cost I Emb tbl hc1 c)

private theorem simAdv_prim_fit {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hLiftProb : ∀ {α : Type} (oa : ProbComp α) (s : σ), Inv s →
      ∀ q ∈ support ((simulateQ impl (liftM oa : OracleComp (unifSpec + W) α)).run s),
        q.1 ∈ support (liftM oa : OracleComp (unifSpec + W) α) ∧ Inv q.2)
    {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {pq : SessPrimQuery ℓ Pt}
    (hi : i = .inr (.inl pq))
    {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α}
    {A_pred : α → Prop}
    (hPrim : ∀ u ∈ support (P.simAdv W i), A_pred (dec u))
    {s : σ} (hs : Inv s)
    {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
    (hq : q ∈ support ((simulateQ impl (P.simAdv W i)).run s)) :
    A_pred (dec q.1) ∧ Inv q.2 := by
  subst hi
  have hsim : P.simAdv W (.inr (.inl pq)) = liftM (P.impl pq) := rfl
  rw [hsim] at hq hPrim
  obtain ⟨hq1, hq2⟩ := hLiftProb (P.impl pq) s hs q hq
  exact ⟨hPrim q.1 hq1, hq2⟩

private theorem simAdv_chal_fit {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv)
    {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {t : W.Domain}
    (hi : i = .inr (.inr t))
    {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α}
    {ansBack : W.Range t → α}
    (hdec : HEq dec ansBack)
    {A_pred : α → Prop}
    (hChal : ∀ y : W.Range t, WFit t y → A_pred (ansBack y))
    {s : σ} (hs : Inv s)
    {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
    (hq : q ∈ support ((simulateQ impl (P.simAdv W i)).run s)) :
    A_pred (dec q.1) ∧ Inv q.2 := by
  subst hi
  cases hdec
  have hsim : P.simAdv W (.inr (.inr t)) = liftM ((unifSpec + W).query (.inr t)) := rfl
  rw [hsim, simulateQ_spec_query] at hq
  obtain ⟨hwf, hinv⟩ := hFit.chal_fit t s hs q hq
  exact ⟨hChal q.1 hwf, hinv⟩

theorem answersInSInvQ_fsCapChalS {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type}
    {W : OracleSpec ιW} [∀ t, Inhabited (W t)] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : WireSurj W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {Q : ∀ g : (fsPadIface ℓ Pt P.C P.encT W I).Tag,
      ((fsPadIface ℓ Pt P.C P.encT W I).dom g).denote → Prop}
    {A : AnsPred (fsPadIface ℓ Pt P.C P.encT W I)}
    (hdflt : ∀ g' x', Q g' x' →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x'
        (advDflt ℓ Pt W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x'))))
    (hPrimInl : ∀ o x', Q (.inl (.inl o)) x' →
      ∀ u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc (.inl (.inl o)) x')),
        A (.inl (.inl o)) x' ((fsPadIface ℓ Pt P.C P.encT W I).dec (.inl (.inl o)) x' u))
    (hPrimRest : ∀ r x', Q (.inr r) x' →
      ∀ u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc (.inr r) x')),
        A (.inr r) x' ((fsPadIface ℓ Pt P.C P.encT W I).dec (.inr r) x' u))
    (hChal : ∀ g₀ x', Q (.inl (.inr (.inr g₀))) x' →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) :
    let J := fsPadIface ℓ Pt P.C P.encT W I
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
    AnswersInSInvQ (I := J) (chal ∘ₛ wireBridge J) Q (fun _ => 0) A
      (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) := by
  let J := fsPadIface ℓ Pt P.C P.encT W I
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
  have heqLift : ∀ {α : Type} (oa : ProbComp α),
      (liftM oa : OracleComp (unifSpec + W) α) =
        simulateQ (QueryImpl.mk fun n => (liftM ((unifSpec + W).query (.inl n)) :
          OracleComp (unifSpec + W) (unifSpec.Range n)) : QueryImpl unifSpec _) oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind n mx ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      exact (bind_congr fun u => (ih u).symm).symm
  have hLiftProb : ∀ {α : Type} (oa : ProbComp α) (s : σ), Inv s →
      ∀ q ∈ support ((simulateQ impl (liftM oa : OracleComp (unifSpec + W) α)).run s),
        q.1 ∈ support (liftM oa : OracleComp (unifSpec + W) α) ∧ Inv q.2 := by
    intro α oa
    rw [heqLift oa]
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro s hs q hq
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq ⊢
      subst hq; exact ⟨rfl, hs⟩
    | query_bind n k ih =>
      intro s hs q hq
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, support_bind,
        Set.mem_iUnion, exists_prop] at hq ⊢
      obtain ⟨z, hz, hqk⟩ := hq
      obtain ⟨hq1, hq2⟩ := ih z.1 z.2 (hFit.coin_inv n s hs z hz) q hqk
      exact ⟨⟨z.1, by simp, hq1⟩, hq2⟩
  refine answersInSInvQ_comp_wireBridge (I := J) chal Q (fun _ => 0) A
    (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) ?_ ?_
  · intro _ u bs hbs p hp
    have hfwd : J.fwdU u =
        (liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl u)) :
          OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) (unifSpec.Range u)) := by
      change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u) = _
      rw [hIU u]; simp [TEmbed.impl, TEmbed.mid]
    rw [hfwd, simulateQ_spec_query] at hp
    have hnc : ¬ ∃ j : Fin 2, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 := by
      rintro ⟨j, hj, -⟩; fin_cases j <;> simp [advCls] at hj
    change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 then
        pure (advDflt ℓ Pt W (.inl u), bs)
      else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) (.inl u) bs.1, q.2))) <$>
        ((impl ∘ₛ P.simAdv W) (.inl u)).run bs.2)) at hp
    simp only [hnc, ↓reduceIte, support_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [QueryImpl.apply_compose] at hq
    change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run bs.2) at hq
    rw [simulateQ_spec_query] at hq
    exact hFit.coin_inv u bs.2 hbs q hq
  · intro _ g' x' bs _ hqx hbs p hp
    change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j (J.enc g' x') = true ∧ bs.1 j = 0 then
        pure (advDflt ℓ Pt W (J.enc g' x'), bs)
      else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) (J.enc g' x') bs.1, q.2))) <$>
        ((impl ∘ₛ P.simAdv W) (J.enc g' x')).run bs.2)) at hp
    split_ifs at hp with hblk
    · simp only [support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨hdflt g' x' hqx, hbs⟩
    · rw [support_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [QueryImpl.apply_compose] at hq
      rcases g' with (o | (⟨_, h⟩ | g₀)) | r
      · have hpq : J.enc (.inl (.inl o)) x' =
            .inr (.inl ((fsCovAdv ℓ Pt P.C P.encT W).toP o.1 o.2 x')) :=
          (fsCovAdv ℓ Pt P.C P.encT W).q_eq o.1 o.2 x'
        exact simAdv_prim_fit P (@hLiftProb) hpq (hPrimInl o x' hqx) hbs hq
      · exact nomatch h
      · have he : J.enc (.inl (.inr (.inr g₀))) x' = .inr (.inr (hI.toQ g₀ x')) := by
          change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') = _
          rw [hI.enc_eq g₀ x']; rfl
        have hdec : HEq (J.dec (.inl (.inr (.inr g₀))) x') (hI.ansBack g₀ x') :=
          (fsPadSurj ℓ Pt P.C P.encT W I hI).dec_heq (.inl (.inr (.inr g₀))) x'
        exact simAdv_chal_fit P hFit he hdec (hChal g₀ x' hqx) hbs hq
      · have hpq : J.enc (.inr r) x' = .inr (.inl ⟨r.1, sessDomIn ℓ Pt r.1 x'⟩) := rfl
        exact simAdv_prim_fit P (@hLiftProb) hpq (hPrimRest r x' hqx) hbs hq

theorem answersInSInvQ_fsCapChal_coin {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) {w : ℕ} {hw : 0 < w}
    {Q : ∀ g : (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).Tag,
      ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dom g).denote → Prop}
    {A : AnsPred (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)}
    (hdflt : ∀ g' x', Q g' x' →
      A g' x' ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x'
        (coinDflt ℓ Pt ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x'))))
    (himpl : ∀ g' x', Q g' x' →
      ∀ u ∈ support (P.simCoin ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x')),
        A g' x' ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x' u)) :
    let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
    let chal := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin
    AnswersInSInvQ (I := Jc) (chal ∘ₛ wireBridge Jc) Q (fun _ => 0) A
      (fun _ (_ : Fin 1 → ℕ) => True) := by
  let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
  let chal := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin
  refine answersInSInvQ_comp_wireBridge (I := Jc) chal Q (fun _ => 0) A
    (fun _ (_ : Fin 1 → ℕ) => True) (fun _ _ _ _ _ _ => trivial) ?_
  intro _ g' x' b _ hqx _ p hp
  change p ∈ support (if ∃ j, coinCls ℓ Pt j (Jc.enc g' x') = true ∧ b j = 0 then
      pure (coinDflt ℓ Pt (Jc.enc g' x'), b)
    else (fun u => (u, capDec (coinCls ℓ Pt) (Jc.enc g' x') b)) <$> P.simCoin (Jc.enc g' x'))
    at hp
  split_ifs at hp with hblk
  · simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact ⟨hdflt g' x' hqx, trivial⟩
  · rw [support_map] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    exact ⟨himpl g' x' hqx u hu, trivial⟩

theorem eval_reSampC_probComp {S : Sig} {O : Ops S} {I₀ : Iface S unifSpec}
    (f₀ : SampFn I₀) (hf : ∀ s x, f₀ s x =ᵈ I₀.smp.samp s x)
    (hIU : ∀ n, I₀.fwdU n = (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I₀ Γ t) (ρ : Env Γ) :
    (reSampC f₀ c).eval ρ =ᵈ c.eval ρ := by
  have hdeq := eval_reSampC f₀ hf c ρ
  have hc : ∀ n, simulateQ (QueryImpl.id' unifSpec) (I₀.fwdU n) =ᵈ $[0..n] := fun n => by
    rw [hIU n, simulateQ_id']
    exact EvalDistEq.refl _
  simpa only [simulateQ_id'] using hdeq.probComp (QueryImpl.id' unifSpec) hc

theorem evalRAMPhase_transport_bridge {S : Sig} {ι : Type} {T : OracleSpec ι}
    [BitCodec T.Domain] [BitCodec (Σ q : T.Domain, T.Range q)]
    {J : Iface S (unifSpec + T)}
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (e : WireIso (wireSpec J) T)
    (hcompat : ∀ q, simulateQ (unifBridge T).toQueryImpl (e.impl q) = wireBridge J q)
    {σ : Type} (chal₀ : QueryImpl (unifSpec + T) (StateT σ ProbComp))
    {w r : ℕ} (prog : MainSecurity.RAMProgram r) (fuel : ℕ) (snap : RAMSnapshot r)
    (bs_in : List Bool) :
    simulateQ (chal₀ ∘ₛ (unifBridge T).toQueryImpl)
      (evalRAMPhase (spec := T) w RAMMacros.none prog fuel snap bs_in) =
    simulateQ (chal₀ ∘ₛ wireBridge J)
      (evalRAMPhase (spec := wireSpec J) w RAMMacros.none prog fuel snap bs_in) := by
  rw [evalRAMPhase_transport e, ← QueryImpl.simulateQ_compose]
  have hChalEq : (chal₀ ∘ₛ (unifBridge T).toQueryImpl) ∘ₛ e.impl = chal₀ ∘ₛ wireBridge J := by
    apply QueryImpl.ext
    intro q
    change simulateQ (chal₀ ∘ₛ (unifBridge T).toQueryImpl) (e.impl q) =
      simulateQ chal₀ (wireBridge J q)
    rw [QueryImpl.simulateQ_compose]
    exact congrArg (simulateQ chal₀) (hcompat q)
  rw [hChalEq]

theorem phaseCoup_eval_support {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (A : AnsPred J) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    {σ α : Type} (chal₀ : QueryImpl T (StateT σ ProbComp)) (Inv : ℕ → σ → Prop)
    (hAns : AnswersInSInvQ (chal₀ ∘ₛ wireBridge J) Q (fun _ => 0) A Inv)
    {Γ : List (Ty S)} {t : Ty S} {Rel : α → t.denote → Prop}
    {X : OracleComp (unifSpec + wireSpec J) α} {c : Comp O J Γ t} {ρ : Env Γ}
    (hC : Coup Rel (simulateQ (liftImpl (implA J A)) X)
      (simulateQ (liftImpl (implA J A)) (id <$> wireEval c ρ)))
    (hQ : compQFit A Q c ρ)
    {s : σ} (hs : Inv 0 s)
    {p : α × σ} (hp : p ∈ support ((simulateQ (chal₀ ∘ₛ wireBridge J) X).run s)) :
    ∃ y : t.denote, y ∈ gsupp J A (wireEval c ρ) ∧
      (y, p.2) ∈ support ((simulateQ chal₀ (c.eval ρ)).run s) ∧ Rel p.1 y := by
  have hQW : GuardedQueriesWithin J A Q (fun _ => 0) 0 (id <$> wireEval c ρ) := by
    rw [id_map]
    have h1 := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) c ρ hQ
    rwa [comp_queries_zero] at h1
  obtain ⟨y, hg, hraw, hrel⟩ :=
    coup_support_of_implA_q A Q (fun _ => 0) 0 (chal₀ ∘ₛ wireBridge J) Inv hAns hC hQW hs hp
  rw [id_map] at hg hraw
  rw [QueryImpl.simulateQ_compose, wireBridge_sound] at hraw
  exact ⟨y, hg, hraw, hrel⟩

theorem phaseCoup_map_eval_support {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (A : AnsPred J) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    {σ α β : Type} (chal₀ : QueryImpl T (StateT σ ProbComp)) (Inv : ℕ → σ → Prop)
    (hAns : AnswersInSInvQ (chal₀ ∘ₛ wireBridge J) Q (fun _ => 0) A Inv)
    {Γ : List (Ty S)} {t : Ty S} {Rel : α → β → Prop}
    (m : t.denote → β) (R : β → Prop)
    {X : OracleComp (unifSpec + wireSpec J) α} {c : Comp O J Γ t} {ρ : Env Γ}
    (hC0 : Coup Rel (simulateQ (liftImpl (implA J A)) X)
      (simulateQ (liftImpl (implA J A)) (m <$> wireEval c ρ)))
    (hRch : ∀ v ∈ gsupp J A (wireEval c ρ), R (m v))
    (hQ : compQFit A Q c ρ)
    {s : σ} (hs : Inv 0 s)
    {p : α × σ} (hp : p ∈ support ((simulateQ (chal₀ ∘ₛ wireBridge J) X).run s)) :
    ∃ v : t.denote, (v, p.2) ∈ support ((simulateQ chal₀ (c.eval ρ)).run s) ∧
      Rel p.1 (m v) ∧ R (m v) := by
  have hC := coup_restrict_map (implA J A) A (answersIn_implA A) _ (wireEval c ρ) m R
    (fun v hv => hRch v hv) hC0
  have hQW : GuardedQueriesWithin J A Q (fun _ => 0) 0 (m <$> wireEval c ρ) := by
    refine guardedQueriesWithin_map m _ 0 ?_
    have h1 := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) c ρ hQ
    rwa [comp_queries_zero] at h1
  obtain ⟨y, -, hraw, hrel, hRv⟩ :=
    coup_support_of_implA_q A Q (fun _ => 0) 0 (chal₀ ∘ₛ wireBridge J) Inv hAns hC hQW hs hp
  rw [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hraw
  obtain ⟨⟨v, s'⟩, hrawW, heq⟩ := hraw
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  rw [QueryImpl.simulateQ_compose, wireBridge_sound] at hrawW
  exact ⟨v, hrawW, hrel, hRv⟩

end Computational.Proofs.WordRAM.Session.AutoSessRestCongr
