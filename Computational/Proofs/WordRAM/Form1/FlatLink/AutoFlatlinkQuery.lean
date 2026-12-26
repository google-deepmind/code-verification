/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit -- proof-setup: allow-public-import AllQ appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import restrictAnsPred, specAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import ramMPrimCountAt appears in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt appears in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import liftPred, ramExec appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import restrictHonest, specHonest appear in public signatures
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Shared Query-Bound, `AllQ`, and `ramMPrimCountAt` Helpers (`AutoFlatlinkQuery`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Consolidates repeated `IsQueryBoundP`, `AllQ`, `restrictAnsAt`/`restrictHonest`/`restrictAnsPred`,
`ramStepWithin` non-query/query-count, and `ramMPrimCountAt → IsQueryBoundP` lemmas shared across
`FlatBank3Abort`, `FlatCliModelInstKindCore`, `FlatSessionPrologue`, and `FlatSessionPrologueCli`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits RAMCfg RAMInstr RAMMacros RAMProgram
  RAMSnapshot RAMStep ShortAnsAt packBits ramInstrPreCost ramRunHaltsAt ramStep ramStepWithin
  restrictAnsAt specAnsAt supportAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (AllQ allQ_map allQ_query
  allQ_query_bind_iff allQ_simulateQ)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (ramMPrimCountAt)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred ramExec ramExec_step
  ramStepWithin_eq_fault_of_le)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (pc_lt_length_of_ramRunHaltsAt)

theorem aflIsQueryBoundP_of_eq {ι : Type} {T : OracleSpec ι} {α : Type}
    {X : OracleComp T α} {p : ι → Prop} [DecidablePred p] {n m : ℕ}
    (h : IsQueryBoundP X p n) (heq : n = m) : IsQueryBoundP X p m := heq ▸ h

theorem aflIsQueryBoundP_mono_nat {ι : Type} {T : OracleSpec ι} {α : Type}
    {X : OracleComp T α} {p : ι → Prop} [DecidablePred p] {n m : ℕ}
    (h : IsQueryBoundP X p n) (hnm : n ≤ m) : IsQueryBoundP X p m := by
  induction X using OracleComp.inductionOn generalizing n m with
  | pure _ => simp
  | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨h.1.imp_right fun hp => by omega, fun u => ?_⟩
      by_cases hp : p t <;> simp only [hp, ↓reduceIte] at h ⊢
      · exact ih u (by simpa [hp] using h.2 u) (by omega)
      · exact ih u (by simpa [hp] using h.2 u) hnm

theorem aflIsQueryBoundP_mono_pred {ι : Type} {T : OracleSpec ι}
    {p₁ p₂ : ι → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hImp : ∀ t, p₂ t → p₁ t) {α : Type} (X : OracleComp T α) {n : ℕ}
    (h : IsQueryBoundP X p₁ n) : IsQueryBoundP X p₂ n := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure _ => simp
  | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨h.1.imp (fun hnp hp2 => hnp (hImp t hp2)) id, fun u => ?_⟩
      by_cases hp2 : p₂ t
      · simp only [hp2, ↓reduceIte]; exact ih u (by simpa [hImp t hp2] using h.2 u)
      · simp only [hp2, ↓reduceIte]
        by_cases hp1 : p₁ t
        · exact aflIsQueryBoundP_mono_nat (ih u (by simpa [hp1] using h.2 u)) (Nat.sub_le n 1)
        · exact ih u (by simpa [hp1] using h.2 u)

theorem aflIsQueryBoundP_min {ι : Type} {T : OracleSpec ι} {α : Type}
    {X : OracleComp T α} {p : ι → Prop} [DecidablePred p] {n m : ℕ}
    (hn : IsQueryBoundP X p n) (hm : IsQueryBoundP X p m) : IsQueryBoundP X p (min n m) := by
  by_cases h : n ≤ m
  · rwa [Nat.min_eq_left h]
  · rwa [Nat.min_eq_right (Nat.le_of_not_le h)]

theorem aflIsQueryBoundP_bind_add {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : spec.Domain → Prop} [DecidablePred P]
    {oa : OracleComp spec α} {f : α → OracleComp spec β} {n₁ n₂ : ℕ}
    (hoa : IsQueryBoundP oa P n₁) (hf : ∀ a ∈ support oa, IsQueryBoundP (f a) P n₂) :
    IsQueryBoundP (oa >>= f) P (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ with
  | pure a =>
      simp only [pure_bind]
      exact aflIsQueryBoundP_mono_nat (hf a (by simp)) (Nat.le_add_left n₂ n₁)
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hoa
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      by_cases hP : P q
      · simp only [hP, not_true_eq_false, false_or, ↓reduceIte] at hoa ⊢
        refine ⟨by omega, fun a => ?_⟩
        rw [show n₁ + n₂ - 1 = (n₁ - 1) + n₂ by omega]
        exact ih a (hoa.2 a) fun b hb => hf b (by rw [mem_support_bind_iff]; exact ⟨a, by simp, hb⟩)
      · simp only [hP, not_false_eq_true, true_or, ↓reduceIte, true_and] at hoa ⊢
        exact fun a => ih a (hoa a) fun b hb => hf b (by rw [mem_support_bind_iff]; exact ⟨a, by simp, hb⟩)

theorem aflIsQueryBoundP_bind_drop {ι : Type} {T : OracleSpec ι} {α β γ : Type}
    {Pr : T.Domain → Prop} [DecidablePred Pr] {k : ℕ} {v : γ}
    {A : OracleComp T α} {B : α → OracleComp T β} (hAB : IsQueryBoundP (A >>= B) Pr k) :
    IsQueryBoundP (A >>= fun _ => pure v) Pr k := by
  induction A using OracleComp.inductionOn generalizing k with
  | pure _ => simp
  | query_bind q kA ihA =>
      rw [bind_assoc, isQueryBoundP_query_bind_iff] at hAB ⊢
      exact ⟨hAB.1, fun u => by
        by_cases hq : Pr q <;> (simp only [hq, ↓reduceIte]; exact ihA u (by simpa [hq] using hAB.2 u))⟩

theorem aflAllQ_bind_drop {ι : Type} {T : OracleSpec ι} {α β γ : Type}
    {Pq : T.Domain → Prop} {v : γ} {A : OracleComp T α} {B : α → OracleComp T β}
    (hAB : AllQ Pq (A >>= B)) : AllQ Pq (A >>= fun _ => pure v) := by
  induction A using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q kA ihA =>
      rw [bind_assoc] at hAB ⊢
      have hs0 := (allQ_query_bind_iff Pq q _).1 hAB
      exact (allQ_query_bind_iff Pq q _).2 ⟨hs0.1, fun u => ihA u (hs0.2 u)⟩

theorem aflIsQueryBoundP_restrictAnsAt_inr {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (Pr : W.Domain → Bool) {α : Type}
    (oa : OracleComp (unifSpec + W) α) {k : ℕ}
    (h : IsQueryBoundP oa (fun q => liftPred Pr q = true) k) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) oa)
      (fun q => liftPred Pr q = true) k := by
  induction oa using OracleComp.inductionOn generalizing k with
  | pure _ => simp
  | query_bind i mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      rcases i with u | wq
      · change IsQueryBoundP ((liftM ((unifSpec + specAnsAt W ansW).query (.inl u)) : OracleComp _ _) >>= _) _ k
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp [liftPred]), fun v => ih v (by simpa [liftPred] using h.2 v)⟩
      · change IsQueryBoundP ((Subtype.val <$> (liftM (OracleSpec.query (spec := unifSpec + specAnsAt W ansW) (.inr wq)) : OracleComp _ _)) >>= fun u => simulateQ (restrictAnsAt (spec := W) ansW) (mx u)) _ k
        rw [bind_map_left]
        change IsQueryBoundP ((liftM ((unifSpec + specAnsAt W ansW).query (.inr wq)) : OracleComp _ _) >>= _) _ k
        rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun ans => ih ans.1 (h.2 ans.1)⟩

theorem aflIsQueryBoundP_restrictHonest_of_restrictAnsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {H : (q : W.Domain) → W.Range q → Prop}
    (hSub : ∀ q a, H q a → ShortAnsAt W ansW q a)
    (Pr : W.Domain → Bool) {α : Type} (oa : OracleComp (unifSpec + W) α) {k : ℕ}
    (h : IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) oa) (fun q => liftPred Pr q = true) k) :
    IsQueryBoundP (simulateQ (restrictHonest H) oa) (fun q => liftPred Pr q = true) k := by
  induction oa using OracleComp.inductionOn generalizing k with
  | pure _ => simp
  | query_bind i mx ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query] at h ⊢
      rcases i with u | wq
      · change IsQueryBoundP ((liftM ((unifSpec + specAnsAt W ansW).query (.inl u)) : OracleComp _ _) >>= _) _ k at h
        change IsQueryBoundP ((liftM ((unifSpec + specHonest W H).query (.inl u)) : OracleComp _ _) >>= _) _ k
        rw [isQueryBoundP_query_bind_iff] at h ⊢
        exact ⟨Or.inl (by simp [liftPred]), fun v => ih v (by simpa [liftPred] using h.2 v)⟩
      · change IsQueryBoundP ((Subtype.val <$> (liftM (OracleSpec.query (spec := unifSpec + specAnsAt W ansW) (.inr wq)) : OracleComp _ _)) >>= fun u => simulateQ (restrictAnsAt (spec := W) ansW) (mx u)) _ k at h
        change IsQueryBoundP ((Subtype.val <$> (liftM (OracleSpec.query (spec := unifSpec + specHonest W H) (.inr wq)) : OracleComp _ _)) >>= fun u => simulateQ (restrictHonest H) (mx u)) _ k
        rw [bind_map_left] at h ⊢
        change IsQueryBoundP ((liftM ((unifSpec + specAnsAt W ansW).query (.inr wq)) : OracleComp _ _) >>= _) _ k at h
        change IsQueryBoundP ((liftM ((unifSpec + specHonest W H).query (.inr wq)) : OracleComp _ _) >>= _) _ k
        rw [isQueryBoundP_query_bind_iff] at h ⊢
        exact ⟨h.1, fun ans => ih ans.1 (h.2 ⟨ans.1, hSub wq ans.1 ans.2⟩)⟩

theorem aflAllQ_of_allGameQueriesFit {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {α : Type} (Pq : ℕ ⊕ G.Domain → Prop) (hL : ∀ u, Pq (.inl u))
    (hR : ∀ t, (BitCodec.encode t).length ≤ n → Pq (.inr t)) (oa : OracleComp (unifSpec + G) α)
    (h : AllGameQueriesFit n oa) : AllQ Pq oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | t
      · exact (allQ_query_bind_iff Pq (.inl u) mx).2 ⟨hL u, fun v => ih v (h v)⟩
      · exact (allQ_query_bind_iff Pq (.inr t) mx).2 ⟨hR t h.1, fun v => ih v (h.2 v)⟩

theorem aflAllQ_restrictAnsAt {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (n : ℕ) (ansG : G.Domain → ℕ) {α : Type}
    {Pq : ℕ ⊕ G.Domain → Prop} (hL : ∀ u, Pq (.inl u))
    (hR : ∀ gq, (BitCodec.encode gq).length ≤ n → Pq (.inr gq))
    (oa : OracleComp (unifSpec + G) α) (h : AllGameQueriesFit n oa) :
    AllQ Pq (simulateQ (restrictAnsAt (spec := G) ansG) oa) := by
  refine allQ_simulateQ Pq Pq _ (fun q hq => ?_) oa (aflAllQ_of_allGameQueriesFit Pq hL hR oa h)
  rcases q with u | gq
  · simpa [restrictAnsAt] using allQ_query (T := unifSpec + specAnsAt G ansG) Pq (.inl u) (hL u)
  · dsimp only [restrictAnsAt]
    exact allQ_map Pq (liftM (OracleSpec.query (spec := unifSpec + specAnsAt G ansG) (.inr gq)) : OracleComp _ _) Subtype.val
      (allQ_query (T := unifSpec + specAnsAt G ansG) Pq (.inr gq) hq)

theorem aflIsQueryBoundP_liftM_prob_mem {ι : Type} {W' : OracleSpec ι}
    {Pr : ℕ ⊕ ι → Prop} [DecidablePred Pr] (hCoin : ∀ u, ¬ Pr (.inl u))
    {α β : Type} (p : ProbComp α) {F : α → OracleComp (unifSpec + W') β} {k : ℕ}
    (hB : IsQueryBoundP ((liftM p : OracleComp (unifSpec + W') α) >>= F) Pr k)
    {a : α} (ha : a ∈ support p) : IsQueryBoundP (F a) Pr k := by
  induction p using OracleComp.inductionOn with
  | pure x => simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha; simpa using hB
  | query_bind u mx ih =>
      simp only [mem_support_bind_iff] at ha; obtain ⟨v, _, hav⟩ := ha
      change IsQueryBoundP (((liftM ((unifSpec + W').query (.inl u)) : OracleComp _ _) >>= fun v' => (liftM (mx v') : OracleComp _ α)) >>= F) Pr k at hB
      rw [bind_assoc, isQueryBoundP_query_bind_iff] at hB
      have hv := hB.2 v; simp only [hCoin u, ↓reduceIte] at hv; exact ih v hv hav

theorem aflAllQ_liftM_prob_mem {ι : Type} {W' : OracleSpec ι}
    {Pq : ℕ ⊕ ι → Prop} {α β : Type} (p : ProbComp α) {F : α → OracleComp (unifSpec + W') β}
    (hA : AllQ Pq ((liftM p : OracleComp (unifSpec + W') α) >>= F))
    {a : α} (ha : a ∈ support p) : AllQ Pq (F a) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha; simpa using hA
  | query_bind u mx ih =>
      simp only [mem_support_bind_iff] at ha; obtain ⟨v, _, hav⟩ := ha
      change AllQ Pq (((liftM ((unifSpec + W').query (.inl u)) : OracleComp _ _) >>= fun v' => (liftM (mx v') : OracleComp _ α)) >>= F) at hA
      rw [bind_assoc] at hA; exact ih v (((allQ_query_bind_iff Pq (.inl u) _).1 hA).2 v) hav

theorem aflOracleComp_map_subtype_val_inj {ι : Type} {T : OracleSpec.{0, 0} ι}
    {α : Type} {P : α → Prop} {x y : OracleComp T { a : α // P a }}
    (h : Subtype.val <$> x = Subtype.val <$> y) : x = y := by
  induction x generalizing y with
  | pure a =>
      cases y with
      | pure b => change PFunctor.FreeM.pure a.1 = PFunctor.FreeM.pure b.1 at h; injection h with hab; exact congrArg PFunctor.FreeM.pure (Subtype.ext hab)
      | queryBind q' k' => change PFunctor.FreeM.pure a.1 = OracleComp.queryBind (spec := T) q' _ at h; cases h
  | queryBind q k ih =>
      cases y with
      | pure b => change OracleComp.queryBind (spec := T) q _ = PFunctor.FreeM.pure b.1 at h; cases h
      | queryBind q' k' =>
          change OracleComp.queryBind (spec := T) q (fun u => Subtype.val <$> k u) = OracleComp.queryBind (spec := T) q' (fun u => Subtype.val <$> k' u) at h
          injection h with hq hk; subst hq
          exact congrArg (OracleComp.queryBind (spec := T) q) (funext fun u => ih u (congrFun (eq_of_heq hk) u))

theorem aflMap_liftM_probComp {ι : Type} {W : OracleSpec ι} {α β : Type} (f : α → β) (c : ProbComp α) :
    f <$> (liftM c : OracleComp (unifSpec + W) α) = (liftM (f <$> c) : OracleComp (unifSpec + W) β) := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx _ => simp [map_eq_bind_pure_comp, bind_assoc]

theorem aflSimulateQ_restrictAnsAt_liftM_probComp {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) {α : Type} (c : ProbComp α) :
    simulateQ (restrictAnsAt (spec := W) ansW) (liftM c : OracleComp (unifSpec + W) α) =
      (liftM c : OracleComp (unifSpec + specAnsAt W ansW) α) := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      change simulateQ (restrictAnsAt (spec := W) ansW) ((liftM (OracleSpec.query (spec := unifSpec + W) (.inl u)) : OracleComp _ _) >>= fun r => liftM (mx r)) =
        ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt W ansW) (.inl u)) : OracleComp _ _) >>= fun r => liftM (mx r))
      rw [simulateQ_bind, simulateQ_spec_query]; exact bind_congr fun r => ih r

theorem aflSimulateQ_restrictAnsPred_liftM_probComp {ι : Type} {W : OracleSpec ι}
    {P : (q : W.Domain) → W.Range q → Prop} {α : Type} (c : ProbComp α) :
    simulateQ (restrictAnsPred (spec := W) P) (liftM c : OracleComp (unifSpec + W) α) =
      (liftM c : OracleComp (unifSpec + specAnsPred W P) α) := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      change simulateQ (restrictAnsPred (spec := W) P) ((liftM (OracleSpec.query (spec := unifSpec + W) (.inl u)) : OracleComp _ _) >>= fun r => liftM (mx r)) =
        ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred W P) (.inl u)) : OracleComp _ _) >>= fun r => liftM (mx r))
      rw [simulateQ_bind, simulateQ_spec_query]; exact bind_congr fun r => ih r

theorem aflPost_of_some_mem_support_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r} {out : List Bool} {c_end : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q S ansB memOK post fuel c →
      some (out, c_end) ∈ support (simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p maxTime c)) →
      post out ⟨c_end.data, c_end.touched⟩
  | 0, _, _, _, hH, _ => False.elim hH
  | _ + 1, c, out, c_end, hH, hMem => by
      have hLt : c.time < maxTime := by
        by_contra hGe
        exact hH.2.2.2.2.2 .fault (by rw [ramStepWithin_eq_fault_of_le (Nat.le_of_not_lt hGe)]; simp [supportAnsAt])
      rw [ramExec_step w p maxTime c hLt, simulateQ_bind, mem_support_bind_iff] at hMem
      obtain ⟨st, hst, hRest⟩ := hMem
      cases st with
      | fault => exact False.elim (hH.2.2.2.2.2 .fault hst)
      | halt out' c' =>
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hRest
          obtain ⟨rfl, rfl⟩ := hRest; exact (hH.2.2.2.2.2 (.halt out c_end) hst).2.2.2.2
      | next c' => exact aflPost_of_some_mem_support_ramExec (hH.2.2.2.2.2 (.next c') hst) hRest

theorem aflRamStepWithin_nonQuery_nonRand_pure {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    (hNoQ : ∀ a b d e, p[c.pc]? ≠ some (.query a b d e))
    (hNoR : ∀ d s, p[c.pc]? ≠ some (.rand d s)) :
    ∃ st : RAMStep r, ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure st := by
  unfold ramStepWithin ramStep
  cases hp : p[c.pc]? with
  | none => exact ⟨.fault, by simp⟩
  | some ins =>
      cases ins with
      | query a b d e => exact absurd hp (hNoQ a b d e)
      | rand d s => exact absurd hp (hNoR d s)
      | «macro» _ _ _ _ _ => dsimp only [RAMMacros.none]; simp only [simulateQ_pure, pure_bind, ite_self]; exact ⟨.fault, rfl⟩
      | _ => dsimp only; repeat (first | exact ⟨_, rfl⟩ | split_ifs | simp only [pure_bind])

theorem aflIsQueryBoundP_of_ramMPrimCountAt {ι₁ ι₂ : Type}
    {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    {r w maxTime Q Sp : ℕ} {p : RAMProgram r}
    {ansB : (W₁ + W₂).Domain → ℕ} (hNE : ShortAnsNonemptyAt (W₁ + W₂) ansB)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {P : (unifSpec + specAnsAt (W₁ + W₂) ansB).Domain → Prop} [DecidablePred P]
    (hPUnif : ∀ u, ¬ P (.inl u)) (hPGame : ∀ g, ¬ P (.inr (.inr g))) :
    ∀ {fuel c_rem : ℕ} {c : RAMCfg r},
      ramRunHaltsAt (W₁ + W₂) w p maxTime Q Sp ansB memOK post fuel c →
      ramMPrimCountAt (W₁ + W₂) w p maxTime ansB fuel c_rem c →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W₁ + W₂) ansB)
          (ramExec (spec := W₁ + W₂) w p maxTime c)) P c_rem
  | 0, _, _, hH, _ => False.elim hH
  | _ + 1, c_rem, c, hH, hCnt => by
      have hNoFault : ∀ {st : RAMStep r}, ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c = pure st → st ≠ .fault :=
        fun hSW hEq => hH.2.2.2.2.2 .fault (by rw [hEq] at hSW; rw [hSW]; simp [supportAnsAt])
      have hLt : c.time < maxTime := by
        by_contra hGe; exact hNoFault (ramStepWithin_eq_fault_of_le (Nat.le_of_not_lt hGe)) rfl
      have hpc_lt := pc_lt_length_of_ramRunHaltsAt (W₁ + W₂) hH
      have hp_eq : p[c.pc]? = some p[c.pc] := List.getElem?_eq_getElem hpc_lt
      cases hIns : p[c.pc] with
      | rand d s =>
          have hp : p[c.pc]? = some (.rand d s) := hIns ▸ hp_eq
          have hPre : c.time + 1 ≤ maxTime := by
            by_contra h; exact hNoFault (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, h]) rfl
          have hSW : ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c =
              (liftM (OracleSpec.query (spec := unifSpec + (W₁ + W₂)) (.inl (c.data.regs s))) : OracleComp _ _) >>= fun v =>
                if Fits w v.val then pure (.next ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩) else pure .fault := by
            unfold ramStepWithin ramStep; simp only [hp, ramInstrPreCost, hPre, ↓reduceIte, bind_assoc]
            refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => by split_ifs <;> simp [hPre]
          rw [ramExec_step w p maxTime c hLt, hSW, bind_assoc, simulateQ_bind, simulateQ_spec_query]
          change IsQueryBoundP ((liftM ((unifSpec + specAnsAt (W₁ + W₂) ansB).query (.inl (c.data.regs s))) : OracleComp _ _) >>= _) P c_rem
          rw [isQueryBoundP_query_bind_iff]; simp only [hPUnif, not_false_eq_true, true_or, ↓reduceIte, true_and]
          intro v
          have hFv : Fits w v.val := by
            by_contra hNF
            exact hH.2.2.2.2.2 .fault (by rw [hSW]; simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, restrictAnsAt, mem_support_bind_iff]; exact ⟨v, by simp, by simp [hNF]⟩)
          have hMemV : RAMStep.next ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ ∈
              supportAnsAt (spec := W₁ + W₂) ansB (ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c) := by
            rw [hSW]; simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, restrictAnsAt, mem_support_bind_iff]; exact ⟨v, by simp, by simp [hFv]⟩
          simpa only [hFv, ↓reduceIte, simulateQ_pure, pure_bind] using
            aflIsQueryBoundP_of_ramMPrimCountAt hNE hPUnif hPGame (hH.2.2.2.2.2 _ hMemV) (by have hc0 := hCnt _ hMemV; simpa [hp] using hc0)
      | query ptr len outR outLen =>
          have hp : p[c.pc]? = some (.query ptr len outR outLen) := hIns ▸ hp_eq
          let nw := wordsFor w (c.data.regs len)
          have hPre : c.time + (1 + nw) ≤ maxTime := by
            by_contra h; exact hNoFault (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, nw, h]) rfl
          have hFA : Fits w (c.data.regs ptr + nw) := by
            by_contra h; exact hNoFault (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, nw, h]) rfl
          let bs := unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)
          obtain ⟨q, rem, hDec⟩ : ∃ q rem, BitCodec.decode (α := (W₁ + W₂).Domain) bs = some (q, rem) := by
            cases hd : BitCodec.decode (α := (W₁ + W₂).Domain) bs with
            | none => exact absurd rfl (hNoFault (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, nw, hFA, bs, hd]))
            | some qr => exact ⟨qr.1, qr.2, rfl⟩
          have hSW : ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c =
              (liftM (OracleSpec.query (spec := unifSpec + (W₁ + W₂)) (.inr q)) : OracleComp _ _) >>= fun a =>
                let bits := BitCodec.encode (⟨q, a⟩ : Σ q' : (W₁ + W₂).Domain, (W₁ + W₂).Range q')
                let ws := packBits w bits
                if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧ c.time + 1 + nw + ws.length ≤ maxTime then
                  pure (.next ⟨c.pc + 1, ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs outR) ws⟩,
                    c.time + 1 + nw + ws.length, c.queries + 1,
                    c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪ Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length)⟩)
                else pure .fault := by
            unfold ramStepWithin ramStep; simp only [hp, ramInstrPreCost, nw, hPre, hFA, bs, hDec, ↓reduceIte, bind_assoc]
            refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => by split_ifs <;> simp_all [Finset.union_assoc]
          have hAnsOK : ∀ ans : { a : (W₁ + W₂).Range q // ShortAnsAt (W₁ + W₂) ansB q a },
              let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q', (W₁ + W₂).Range q'); let ws := packBits w bits
              Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧ c.time + 1 + nw + ws.length ≤ maxTime := by
            intro ans; by_contra hBad
            exact hH.2.2.2.2.2 .fault (by rw [hSW]; simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, restrictAnsAt, bind_map_left, mem_support_bind_iff]; exact ⟨ans, by simp, by simp [hBad]⟩)
          have hMemAns : ∀ ans : { a : (W₁ + W₂).Range q // ShortAnsAt (W₁ + W₂) ansB q a },
              let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q', (W₁ + W₂).Range q'); let ws := packBits w bits
              RAMStep.next ⟨c.pc + 1, ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs outR) ws⟩,
                c.time + 1 + nw + ws.length, c.queries + 1,
                c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪ Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length)⟩ ∈
              supportAnsAt (spec := W₁ + W₂) ansB (ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c) := fun ans => by
            rw [hSW]; simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, restrictAnsAt, bind_map_left, mem_support_bind_iff]; exact ⟨ans, by simp, by simp [hAnsOK ans]⟩
          rw [ramExec_step w p maxTime c hLt, hSW, bind_assoc, simulateQ_bind, simulateQ_spec_query]
          have hRA : (restrictAnsAt (spec := W₁ + W₂) ansB) (.inr q) =
              Subtype.val <$> (liftM ((unifSpec + specAnsAt (W₁ + W₂) ansB).query (.inr q)) : OracleComp _ _) := rfl
          rw [hRA, bind_map_left]
          change IsQueryBoundP ((liftM ((unifSpec + specAnsAt (W₁ + W₂) ansB).query (.inr q)) : OracleComp _ _) >>= _) P c_rem
          rw [isQueryBoundP_query_bind_iff]
          rcases q with q1 | q2
          · have hBS : bs.head? = some false := by
              cases hbs : bs with
              | nil => rw [hbs] at hDec; cases hDec
              | cons b tl =>
                  rw [hbs] at hDec; cases b
                  · rfl
                  · change (BitCodec.decode (α := W₂.Domain) tl).map (fun (x, r) => (Sum.inr x, r)) = some (.inl q1, rem) at hDec
                    cases hd2 : BitCodec.decode (α := W₂.Domain) tl <;> simp [hd2] at hDec
            obtain ⟨a0, ha0⟩ := hNE (.inl q1)
            have hc0 := hCnt _ (hMemAns ⟨a0, ha0⟩); simp only [hp, bs, hBS, ↓reduceIte] at hc0
            by_cases hPq : P (.inr (.inl q1))
            · simp only [hPq, not_true_eq_false, false_or, ↓reduceIte]
              refine ⟨hc0.1, fun ans => ?_⟩
              have hcA := hCnt _ (hMemAns ans); simp only [hp, bs, hBS, ↓reduceIte] at hcA
              simpa only [hAnsOK ans, and_self, ↓reduceIte, simulateQ_pure, pure_bind] using
                aflIsQueryBoundP_of_ramMPrimCountAt hNE hPUnif hPGame (hH.2.2.2.2.2 _ (hMemAns ans)) hcA.2
            · simp only [hPq, not_false_eq_true, true_or, ↓reduceIte, true_and]
              intro ans; have hcA := hCnt _ (hMemAns ans); simp only [hp, bs, hBS, ↓reduceIte] at hcA
              simpa only [hAnsOK ans, and_self, ↓reduceIte, simulateQ_pure, pure_bind] using
                aflIsQueryBoundP_mono_nat (aflIsQueryBoundP_of_ramMPrimCountAt hNE hPUnif hPGame (hH.2.2.2.2.2 _ (hMemAns ans)) hcA.2) (Nat.sub_le _ _)
          · have hBS : bs.head? ≠ some false := by
              cases hbs : bs with
              | nil => rw [hbs] at hDec; cases hDec
              | cons b tl =>
                  rw [hbs] at hDec; cases b
                  · change (BitCodec.decode (α := W₁.Domain) tl).map (fun (x, r) => (Sum.inl x, r)) = some (.inr q2, rem) at hDec
                    cases hd1 : BitCodec.decode (α := W₁.Domain) tl <;> simp [hd1] at hDec
                  · simp
            simp only [hPGame q2, not_false_eq_true, true_or, ↓reduceIte, true_and]
            intro ans; have hcA := hCnt _ (hMemAns ans); simp only [hp, bs, hBS, ↓reduceIte] at hcA
            simpa only [hAnsOK ans, and_self, ↓reduceIte, simulateQ_pure, pure_bind] using
              aflIsQueryBoundP_of_ramMPrimCountAt hNE hPUnif hPGame (hH.2.2.2.2.2 _ (hMemAns ans)) hcA
      | _ =>
          obtain ⟨st, hSW⟩ := aflRamStepWithin_nonQuery_nonRand_pure (spec := W₁ + W₂) (w := w) (maxTime := maxTime) (p := p) (c := c)
            (fun a b d e h => by rw [hp_eq, hIns] at h; cases h) (fun d s h => by rw [hp_eq, hIns] at h; cases h)
          rw [ramExec_step w p maxTime c hLt, hSW, pure_bind]
          cases st with
          | fault => exact absurd rfl (hNoFault hSW)
          | halt _ _ => simp
          | next c' =>
              have hMemN : RAMStep.next c' ∈ supportAnsAt (spec := W₁ + W₂) ansB (ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c) := by
                rw [hSW]; simp [supportAnsAt]
              have hcN := hCnt (.next c') hMemN; rw [hp_eq, hIns] at hcN
              exact aflIsQueryBoundP_of_ramMPrimCountAt hNE hPUnif hPGame (hH.2.2.2.2.2 (.next c') hMemN) hcN

end Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
