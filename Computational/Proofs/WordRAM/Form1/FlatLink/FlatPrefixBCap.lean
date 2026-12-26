/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhAnsWordWFSat, bhAnsBudgetTight, deqOnAnsPred, eqOnAnsPred, restrictAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import AdvGameBounded appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import liftPred appear in public signatures
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import BhTargetAdvPerInstanceBounded appear in public signatures
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Session.MapsCongr

/-!
# Shared Public `B_cap` Wrapper & `deqOnAnsPred` Query-Bound Transfer (`FlatPrefixBCap`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only). Exposes
`isQueryBoundP_restrictAnsPred_of_deqOnAnsPred`,
`advGameBounded_of_bhTargetAdvPerInstanceBounded`, `mkBCap`, and `mkBCap_spec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec OracleRangeCodec ShortAnsAt)
open _root_.SignalPqxdh (KeyIndQuery QueryBudget Setup)
open CryptoVerification.E2E (BHDRCtlQuery bhClassifyTarget bhKindCounts bhQueryKind)
open CryptoVerification.E2E.RAM (BhG prefixWire)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight
  deqOnAnsPred eqOnAnsPred restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (bhDfltWF
  bhDfltWF_short_and_wf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded isGameKind
  isQueryBoundP_add_of_or isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)

@[simp] private theorem liftPred_inl_loc {ι : Type} {W : OracleSpec ι} (pred : W.Domain → Bool)
    (u : ℕ) : liftPred pred (.inl u) = false := rfl

@[simp] private theorem liftPred_inr_loc {ι : Type} {W : OracleSpec ι} (pred : W.Domain → Bool)
    (q : W.Domain) : liftPred pred (.inr q) = pred q := rfl

/-! ### 1. `isQueryBoundP_of_deqS_advCoin` & `isQueryBoundP_restrictAnsPred_of_deqOnAnsPred` -/

private noncomputable def scriptedImpl {ι : Type} {W' : OracleSpec ι}
    (hNE : ∀ q : W'.Domain, Nonempty (W'.Range q))
    (p : (unifSpec + W').Domain → Prop) [DecidablePred p] :
    QueryImpl (unifSpec + W')
      (StateT (List (Σ q : W'.Domain, W'.Range q) × ℕ) ProbComp) where
  toFun
  | .inl u => liftM (query (spec := unifSpec) u : ProbComp (Fin (u + 1)))
  | .inr q => fun ⟨scr, cnt⟩ =>
      let cnt' := cnt + if p (.inr q) then 1 else 0
      letI := Classical.decEq W'.Domain
      match scr with
      | [] => pure (Classical.choice (hNE q), ([], cnt'))
      | ⟨q', a'⟩ :: rest =>
          if h : q' = q then pure (h ▸ a', (rest, cnt'))
          else pure (Classical.choice (hNE q), (rest, cnt'))

private theorem simulateQ_run_bind_support {ι σ α β : Type} {T : OracleSpec ι}
    (impl : QueryImpl T (StateT σ ProbComp))
    (m : OracleComp T α) (f : α → OracleComp T β) (s : σ) (z : β × σ) :
    z ∈ support ((simulateQ impl (m >>= f)).run s) ↔
      ∃ p ∈ support ((simulateQ impl m).run s),
        z ∈ support ((simulateQ impl (f p.1)).run p.2) := by
  rw [simulateQ_bind, show ((simulateQ impl m >>= fun a => simulateQ impl (f a)).run s) =
      ((simulateQ impl m).run s >>= fun p => (simulateQ impl (f p.1)).run p.2) by
    simp only [StateT.run_bind], mem_support_bind_iff]

private theorem scriptedImpl_step_support {ι : Type} {W' : OracleSpec ι}
    (hNE : ∀ q : W'.Domain, Nonempty (W'.Range q))
    (p : (unifSpec + W').Domain → Prop) [DecidablePred p]
    (i : (unifSpec + W').Domain) (scr : List (Σ q : W'.Domain, W'.Range q)) (cnt : ℕ)
    (r : (unifSpec + W').Range i) (scr1 : List (Σ q : W'.Domain, W'.Range q)) (cnt1 : ℕ) :
    (r, (scr1, cnt1)) ∈ support ((simulateQ (scriptedImpl hNE p)
        (liftM ((unifSpec + W').query i))).run (scr, cnt)) ↔
      match i with
      | .inl _ => scr1 = scr ∧ cnt1 = cnt
      | .inr q =>
          cnt1 = cnt + (if p (.inr q) then 1 else 0) ∧
          match scr with
          | [] => r = Classical.choice (hNE q) ∧ scr1 = []
          | ⟨q', a'⟩ :: rest =>
              scr1 = rest ∧
              ((∃ h : q' = q, r = h ▸ a') ∨ (q' ≠ q ∧ r = Classical.choice (hNE q))) := by
  rw [simulateQ_spec_query]
  rcases i with u | q
  · dsimp only [scriptedImpl]; rw [StateT.run_liftM, mem_support_bind_iff]
    exact ⟨fun ⟨_, _, hp⟩ => by simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp; exact hp.2,
      fun ⟨h1, h2⟩ => ⟨r, by simp, by simp [h1, h2]⟩⟩
  · dsimp only [scriptedImpl, StateT.run]
    rcases scr with _ | ⟨⟨q', a'⟩, rest⟩
    · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq]; tauto
    · dsimp only; by_cases hEq : q' = q
      · subst hEq; simp only [↓reduceDIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq]
        exact ⟨fun ⟨hr, hs, hc⟩ => ⟨hc, hs, Or.inl ⟨trivial, hr⟩⟩,
          fun ⟨hc, hs, h⟩ => h.elim (fun ⟨_, hr⟩ => ⟨hr, hs, hc⟩) (fun ⟨hne, _⟩ => absurd rfl hne)⟩
      · simp only [hEq, ↓reduceDIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq]
        exact ⟨fun ⟨hr, hs, hc⟩ => ⟨hc, hs, Or.inr ⟨hEq, hr⟩⟩,
          fun ⟨hc, hs, h⟩ => h.elim (fun ⟨he, _⟩ => False.elim he) (fun ⟨_, hr⟩ => ⟨hr, hs, hc⟩)⟩

private theorem probComp_support_nonempty {α : Type} (oa : ProbComp α) :
    (support oa).Nonempty := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind u _ ih =>
      obtain ⟨z, hz⟩ := ih (0 : Fin (u + 1))
      exact ⟨z, (mem_support_bind_iff _ _ _).2 ⟨0, mem_support_query u 0, hz⟩⟩

private theorem scriptedImpl_cnt_props {ι : Type} {W' : OracleSpec ι}
    (hNE : ∀ q : W'.Domain, Nonempty (W'.Range q))
    (p : (unifSpec + W').Domain → Prop) [DecidablePred p] {α : Type} :
    ∀ (Y : OracleComp (unifSpec + W') α) (scr : List (Σ q : W'.Domain, W'.Range q))
      (cnt : ℕ) (z : α × (List (Σ q : W'.Domain, W'.Range q) × ℕ)),
      z ∈ support ((simulateQ (scriptedImpl hNE p) Y).run (scr, cnt)) →
      cnt ≤ z.2.2 ∧
      (∀ d, (z.1, (z.2.1, z.2.2 + d)) ∈ support ((simulateQ (scriptedImpl hNE p) Y).run (scr, cnt + d))) ∧
      (∀ m, (∀ u, ¬ p (.inl u)) → IsQueryBoundP Y p m → z.2.2 ≤ cnt + m) := by
  intro Y; induction Y using OracleComp.inductionOn with
  | pure _ =>
      intro scr cnt z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨le_rfl, fun _ => by simp, fun _ _ _ => by dsimp only; omega⟩
  | query_bind i mx ih =>
      intro scr cnt z hz
      obtain ⟨⟨r, scr1, cnt1⟩, hStep, hz'⟩ := (simulateQ_run_bind_support ..).1 hz
      rw [scriptedImpl_step_support] at hStep
      obtain ⟨hMono, hShift, hLe⟩ := ih r scr1 cnt1 z hz'
      refine ⟨?_, fun d => (simulateQ_run_bind_support ..).2 ⟨(r, (scr1, cnt1 + d)), ?_, hShift d⟩,
        fun m hp0 hB => ?_⟩
      · rcases i with _ | _ <;> (rcases hStep with ⟨_, _⟩; omega)
      · rw [scriptedImpl_step_support]
        rcases i with _ | _
        · rcases hStep with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
        · rcases hStep with ⟨hC, hR⟩; exact ⟨by omega, hR⟩
      · rw [isQueryBoundP_query_bind_iff] at hB
        rcases i with u | q
        · rcases hStep with ⟨rfl, rfl⟩; exact hLe m hp0 (by simpa [hp0 u] using hB.2 r)
        · rcases hStep with ⟨hCnt1, _⟩
          by_cases hpq : p (.inr q)
          · have : 0 < m := hB.1.resolve_left (not_not.mpr hpq)
            have := hLe (m - 1) hp0 (by simpa [hpq] using hB.2 r)
            simp only [hpq, ↓reduceIte] at hCnt1; omega
          · have := hLe m hp0 (by simpa [hpq] using hB.2 r)
            simp only [hpq, ↓reduceIte, Nat.add_zero] at hCnt1; omega

private theorem exists_script_of_not_isQueryBoundP {ι : Type} {W' : OracleSpec ι}
    (hNE : ∀ q : W'.Domain, Nonempty (W'.Range q))
    {p : (unifSpec + W').Domain → Prop} [DecidablePred p] (hp0 : ∀ u, ¬ p (.inl u)) {α : Type} :
    ∀ (Y : OracleComp (unifSpec + W') α) {m : ℕ}, ¬ IsQueryBoundP Y p m →
      ∃ (scr : List (Σ q : W'.Domain, W'.Range q))
        (z : α × (List (Σ q : W'.Domain, W'.Range q) × ℕ)),
        z ∈ support ((simulateQ (scriptedImpl hNE p) Y).run (scr, 0)) ∧ m + 1 ≤ z.2.2 := by
  intro Y; induction Y using OracleComp.inductionOn with
  | pure _ => intro _ hNot; exact absurd (isQueryBoundP_pure _ _ _) hNot
  | query_bind i mx ih =>
      intro m hNot; rw [isQueryBoundP_query_bind_iff] at hNot
      rcases i with u | q
      · have hEx : ∃ v : Fin (u + 1), ¬ IsQueryBoundP (mx v) p m := by
          by_contra hAll; push Not at hAll
          exact hNot ⟨Or.inl (hp0 u), fun v => by simpa [hp0 u] using hAll v⟩
        obtain ⟨v, hv⟩ := hEx; obtain ⟨scr, z, hz, hm⟩ := ih v hv
        exact ⟨scr, z, (simulateQ_run_bind_support ..).2
          ⟨(v, (scr, 0)), (scriptedImpl_step_support ..).2 ⟨rfl, rfl⟩, hz⟩, hm⟩
      · by_cases hZero : p (.inr q) ∧ m = 0
        · rcases hZero with ⟨hpq, rfl⟩
          let a₀ := Classical.choice (hNE q)
          obtain ⟨z, hz⟩ := probComp_support_nonempty ((simulateQ (scriptedImpl hNE p) (mx a₀)).run ([], 1))
          exact ⟨[], z, (simulateQ_run_bind_support ..).2
            ⟨(a₀, ([], 1)), (scriptedImpl_step_support ..).2 (by simp [hpq, a₀]), hz⟩,
            (scriptedImpl_cnt_props hNE p (mx a₀) [] 1 z hz).1⟩
        · have hHead : ¬ p (.inr q) ∨ 0 < m :=
            if hpq : p (.inr q) then Or.inr (Nat.pos_of_ne_zero fun hm0 => hZero ⟨hpq, hm0⟩) else Or.inl hpq
          have hEx : ∃ a : W'.Range q, ¬ IsQueryBoundP (mx a) p (if p (.inr q) then m - 1 else m) := by
            by_contra hAll; push Not at hAll; exact hNot ⟨hHead, hAll⟩
          obtain ⟨a, ha⟩ := hEx; obtain ⟨scr', z', hz', hm'⟩ := ih a ha
          let d : ℕ := if p (.inr q) then 1 else 0
          have hzShift := (scriptedImpl_cnt_props hNE p (mx a) scr' 0 z' hz').2.1 d
          rw [Nat.zero_add] at hzShift
          refine ⟨⟨q, a⟩ :: scr', (z'.1, (z'.2.1, z'.2.2 + d)),
            (simulateQ_run_bind_support ..).2 ⟨(a, (scr', d)),
              (scriptedImpl_step_support ..).2 ⟨by simp [d], rfl, Or.inl ⟨rfl, rfl⟩⟩, hzShift⟩, ?_⟩
          dsimp only [d]; by_cases hpq : p (.inr q)
          · have : 0 < m := hHead.resolve_left (not_not.mpr hpq)
            simp only [hpq, ↓reduceIte] at hm' ⊢; omega
          · simp only [hpq, ↓reduceIte] at hm' ⊢; omega

/-- **`IsQueryBoundP` transfer across `DEqS (advCoin W')`**. -/
theorem isQueryBoundP_of_deqS_advCoin {ι : Type} {W' : OracleSpec ι}
    (hNE : ∀ q : W'.Domain, Nonempty (W'.Range q))
    {α : Type} {Y₁ Y₂ : OracleComp (unifSpec + W') α}
    {p : (unifSpec + W').Domain → Prop} [DecidablePred p] (hp0 : ∀ u, ¬ p (.inl u)) {m : ℕ}
    (hDeq : DEqS (advCoin W') Y₁ Y₂) (hB₁ : IsQueryBoundP Y₁ p m) :
    IsQueryBoundP Y₂ p m := by
  by_contra hNot
  obtain ⟨scr, z, hz₂, hm⟩ := exists_script_of_not_isQueryBoundP hNE hp0 Y₂ hNot
  have hDist := hDeq _ (scriptedImpl hNE p) (by intro _ _; rfl) (scr, 0)
  have hz₁ : z ∈ support ((simulateQ (scriptedImpl hNE p) Y₁).run (scr, 0)) := by
    rwa [OracleComp.support_eq_of_evalDistEq hDist]
  have := (scriptedImpl_cnt_props hNE p Y₁ scr 0 z hz₁).2.2 m hp0 hB₁; omega

private theorem simRestrict_inl {ι : Type} {G : OracleSpec ι}
    (P : (q : G.Domain) → G.Range q → Prop) {α : Type} (u : ℕ)
    (mx : Fin (u + 1) → OracleComp (unifSpec + G) α) :
    simulateQ (restrictAnsPred (spec := G) P) (liftM ((unifSpec + G).query (.inl u)) >>= mx) =
      liftM ((unifSpec + specAnsPred G P).query (.inl u)) >>=
        fun v => simulateQ (restrictAnsPred (spec := G) P) (mx v) := by
  rw [simulateQ_bind, simulateQ_spec_query]; rfl

private theorem simRestrict_inr {ι : Type} {G : OracleSpec ι}
    (P : (q : G.Domain) → G.Range q → Prop) {α : Type} (t : G.Domain)
    (mx : G.Range t → OracleComp (unifSpec + G) α) :
    simulateQ (restrictAnsPred (spec := G) P) (liftM ((unifSpec + G).query (.inr t)) >>= mx) =
      liftM ((unifSpec + specAnsPred G P).query (.inr t)) >>=
        fun u : (specAnsPred G P).Range t => simulateQ (restrictAnsPred (spec := G) P) (mx u.1) := by
  rw [simulateQ_bind, simulateQ_spec_query]
  change (Subtype.val <$> (query (spec := unifSpec + specAnsPred G P) (.inr t) :
    OracleComp (unifSpec + specAnsPred G P) _)) >>= _ = _
  rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp, pure_bind]; rfl

/-- Predicate-guarded `IsQueryBoundP` transfer across `deqOnAnsPred P`. -/
theorem isQueryBoundP_restrictAnsPred_of_deqOnAnsPred {ι : Type} {spec : OracleSpec ι}
    {P : (q : spec.Domain) → spec.Range q → Prop}
    (hNE : ∀ q : spec.Domain, ∃ a : spec.Range q, P q a)
    {α : Type} {X₁ X₂ : OracleComp (unifSpec + spec) α}
    {pred : spec.Domain → Bool} {m : ℕ}
    (hDeq : deqOnAnsPred P X₁ X₂)
    (hB₁ : IsQueryBoundP X₁ (fun q => liftPred pred q = true) m) :
    IsQueryBoundP (simulateQ (restrictAnsPred (spec := spec) P) X₂)
      (fun q => liftPred pred q = true) m := by
  have hB₁_rest : IsQueryBoundP (simulateQ (restrictAnsPred (spec := spec) P) X₁)
      (fun q => liftPred pred q = true) m := by
    clear hDeq; induction X₁ using OracleComp.inductionOn generalizing m with
    | pure _ => simp
    | query_bind i _ ih =>
        rw [isQueryBoundP_query_bind_iff] at hB₁
        rcases i with u | q
        · rw [simRestrict_inl, isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by simp [liftPred]), fun v => ih v (by simpa [liftPred] using hB₁.2 v)⟩
        · rw [simRestrict_inr, isQueryBoundP_query_bind_iff]
          exact ⟨hB₁.1, fun a => ih a.1 (hB₁.2 a.1)⟩
  exact isQueryBoundP_of_deqS_advCoin (W' := specAnsPred spec P)
    (fun q => let ⟨a, ha⟩ := hNE q; ⟨⟨a, ha⟩⟩) (fun _ h => by simp [liftPred] at h) hDeq hB₁_rest

/-! ### 2. Unified Monotone `abortOnCap` & Fold Wrapper -/

/-- Abort (`pure dOut`) immediately if `oa` attempts a `(m + 1)`-th game query matching `pred`. -/
@[expose] def abortOnCap {ι : Type} {G : OracleSpec ι} (pred : G.Domain → Bool)
    (m : ℕ) {α : Type} (dOut : α) (oa : OracleComp (unifSpec + G) α) :
    OracleComp (unifSpec + G) α :=
  OracleComp.construct (C := fun _ => ℕ → OracleComp (unifSpec + G) α) (fun x _ => pure x)
    (fun q _ rec rem => match q with
      | .inl u => (query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) _) >>= fun v => rec v rem
      | .inr t =>
          if pred t then
            match rem with
            | 0 => pure dOut
            | rem' + 1 => (query (spec := unifSpec + G) (.inr t) : OracleComp (unifSpec + G) _) >>= fun a => rec a rem'
          else (query (spec := unifSpec + G) (.inr t) : OracleComp (unifSpec + G) _) >>= fun a => rec a rem)
    oa m

private theorem isQueryBoundP_abortOnCap_self {ι : Type} {G : OracleSpec ι} (pred : G.Domain → Bool)
    (m : ℕ) {α : Type} (dOut : α) (oa : OracleComp (unifSpec + G) α) :
    IsQueryBoundP (abortOnCap pred m dOut oa) (fun q => liftPred pred q = true) m := by
  unfold abortOnCap; induction oa using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind i _ ih =>
      simp only [OracleComp.construct_query_bind]
      rcases i with u | t
      · change IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= _) _ m
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp [liftPred]), fun v => ih v m⟩
      · dsimp only; cases hpt : pred t
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= _) _ m
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by simp [liftPred, hpt]), fun a => by simpa [liftPred, hpt] using ih a m⟩
        · simp only [↓reduceIte]; cases m with
          | zero => simp
          | succ m' =>
              change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= _) _ (m' + 1)
              rw [isQueryBoundP_query_bind_iff]
              exact ⟨Or.inr (Nat.succ_pos m'), fun a => by simpa [liftPred, hpt] using ih a m'⟩

private theorem isQueryBoundP_abortOnCap_pres {ι : Type} {G : OracleSpec ι} (pred : G.Domain → Bool)
    (m : ℕ) {α : Type} (dOut : α) {oa : OracleComp (unifSpec + G) α}
    {P' : (unifSpec + G).Domain → Prop} [DecidablePred P'] {m' : ℕ}
    (h : IsQueryBoundP oa P' m') :
    IsQueryBoundP (abortOnCap pred m dOut oa) P' m' := by
  unfold abortOnCap; induction oa using OracleComp.inductionOn generalizing m m' with
  | pure _ => simp
  | query_bind i _ ih =>
      rw [isQueryBoundP_query_bind_iff] at h; simp only [OracleComp.construct_query_bind]
      rcases i with u | t
      · change IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= _) P' m'
        rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun v => ih v m (h.2 v)⟩
      · dsimp only; split_ifs
        · cases m with
          | zero => simp
          | succ rem' =>
              change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= _) P' m'
              rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun a => ih a rem' (h.2 a)⟩
        · change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= _) P' m'
          rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun a => ih a m (h.2 a)⟩

private theorem eqOnAnsPred_abortOnCap_of_isQueryBoundP {ι : Type} {G : OracleSpec ι}
    (P : (q : G.Domain) → G.Range q → Prop) (pred : G.Domain → Bool) (m : ℕ) {α : Type}
    (dOut : α) (oa : OracleComp (unifSpec + G) α)
    (hB : IsQueryBoundP (simulateQ (restrictAnsPred (spec := G) P) oa)
      (fun q => liftPred pred q = true) m) :
    eqOnAnsPred P (abortOnCap pred m dOut oa) oa := by
  unfold eqOnAnsPred abortOnCap; induction oa using OracleComp.inductionOn generalizing m with
  | pure _ => rfl
  | query_bind i _ ih =>
      simp only [OracleComp.construct_query_bind]
      rcases i with u | t
      · rw [simRestrict_inl, isQueryBoundP_query_bind_iff] at hB
        change simulateQ (restrictAnsPred (spec := G) P) (liftM ((unifSpec + G).query (.inl u)) >>= _) = _
        rw [simRestrict_inl, simRestrict_inl]
        exact congrArg _ (funext fun v => ih v m (by simpa using hB.2 v))
      · rw [simRestrict_inr, isQueryBoundP_query_bind_iff] at hB
        dsimp only; cases hpt : pred t
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change simulateQ (restrictAnsPred (spec := G) P) (liftM ((unifSpec + G).query (.inr t)) >>= _) = _
          rw [simRestrict_inr, simRestrict_inr]
          exact congrArg _ (funext fun u => ih u.1 m (by simpa [hpt] using hB.2 u))
        · simp only [↓reduceIte]
          have hmPos : 0 < m := hB.1.resolve_left (by simp [hpt])
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          change simulateQ (restrictAnsPred (spec := G) P) (liftM ((unifSpec + G).query (.inr t)) >>= _) = _
          rw [simRestrict_inr, simRestrict_inr]
          exact congrArg _ (funext fun u => ih u.1 m' (by simpa [hpt] using hB.2 u))

/-- Apply a list of `(pred, bound)` `abortOnCap` wrappers sequentially. -/
@[expose] def abortCapsFold {ι : Type} {G : OracleSpec ι} {α : Type} (dOut : α)
    (caps : List ((G.Domain → Bool) × ℕ)) (oa : OracleComp (unifSpec + G) α) :
    OracleComp (unifSpec + G) α :=
  caps.foldl (fun acc pb => abortOnCap pb.1 pb.2 dOut acc) oa

private theorem isQueryBoundP_abortCapsFold_pres {ι : Type} {G : OracleSpec ι} {α : Type}
    (dOut : α) (caps : List ((G.Domain → Bool) × ℕ)) {oa : OracleComp (unifSpec + G) α}
    {P' : (unifSpec + G).Domain → Prop} [DecidablePred P'] {m' : ℕ}
    (h : IsQueryBoundP oa P' m') : IsQueryBoundP (abortCapsFold dOut caps oa) P' m' := by
  induction caps generalizing oa with
  | nil => exact h
  | cons pb rest ih => exact ih (isQueryBoundP_abortOnCap_pres pb.1 pb.2 dOut h)

private theorem abortCapsFold_props {ι : Type} {G : OracleSpec ι}
    (P : (q : G.Domain) → G.Range q → Prop) {α : Type} (dOut : α)
    (caps : List ((G.Domain → Bool) × ℕ)) (oa : OracleComp (unifSpec + G) α)
    (hCaps : ∀ pb ∈ caps, IsQueryBoundP (simulateQ (restrictAnsPred (spec := G) P) oa)
      (fun q => liftPred pb.1 q = true) pb.2) :
    eqOnAnsPred P (abortCapsFold dOut caps oa) oa ∧
    ∀ pb ∈ caps, IsQueryBoundP (abortCapsFold dOut caps oa) (fun q => liftPred pb.1 q = true) pb.2 := by
  induction caps generalizing oa with
  | nil => exact ⟨rfl, fun _ h => by simp at h⟩
  | cons pb rest ih =>
      have hEq1 : eqOnAnsPred P (abortOnCap pb.1 pb.2 dOut oa) oa :=
        eqOnAnsPred_abortOnCap_of_isQueryBoundP P pb.1 pb.2 dOut oa (hCaps pb (by simp))
      obtain ⟨hEqR, hBndR⟩ := ih (abortOnCap pb.1 pb.2 dOut oa)
        (fun pb' h' => hEq1.symm ▸ hCaps pb' (List.mem_cons_of_mem _ h'))
      refine ⟨hEqR.trans hEq1, fun pb' h' => ?_⟩
      rcases List.mem_cons.1 h' with rfl | hMem
      · exact isQueryBoundP_abortCapsFold_pres dOut rest (isQueryBoundP_abortOnCap_self pb'.1 pb'.2 dOut oa)
      · exact hBndR pb' hMem

private theorem allGameQueriesFit_iff_noLong {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (n : ℕ) {α : Type} (oa : OracleComp (unifSpec + G) α) :
    AllGameQueriesFit n oa ↔
      IsQueryBoundP oa
        (fun q => liftPred (fun t : G.Domain => decide (n < (BitCodec.encode t).length)) q = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueriesFit]
  | query_bind i mx ih =>
      rcases i with u | t
      · change (∀ v, AllGameQueriesFit n (mx v)) ↔
          IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= mx) _ 0
        rw [isQueryBoundP_query_bind_iff]; simp [ih]
      · change ((BitCodec.encode t).length ≤ n ∧ ∀ a, AllGameQueriesFit n (mx a)) ↔
          IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= mx) _ 0
        rw [isQueryBoundP_query_bind_iff]
        by_cases hle : (BitCodec.encode t).length ≤ n
        · simp [hle, decide_eq_false (not_lt.mpr hle), ih]
        · simp [hle, decide_eq_true (Nat.lt_of_not_ge hle)]

/-! ### 3. `AdvGameBounded` from `BhTargetAdvPerInstanceBounded` & `B_cap` Construction -/

@[expose] def bhPredOnly {S : Setup} {ℓ : ℕ}
    (fKi : KeyIndQuery S → Bool) (fCtl : BHDRCtlQuery S → Bool) (fSm : ℕ → Bool) :
    (BhG S ℓ).Domain → Bool
  | .inl (.inl kq) => fKi kq
  | .inl (.inr ctl) => fCtl ctl
  | .inr ⟨i, _⟩ => fSm i

private theorem liftPred_bhPredOnly_eq {S : Setup} {ℓ : ℕ}
    (fKi : KeyIndQuery S → Bool) (fCtl : BHDRCtlQuery S → Bool) (fSm : ℕ → Bool)
    (q : (unifSpec + BhG S ℓ).Domain) :
    liftPred (bhPredOnly fKi fCtl fSm) q = bhClassifyTarget fKi fCtl fSm q := by
  rcases q with _ | ((_ | _) | ⟨_, _⟩) <;> rfl

theorem advGameBounded_of_bhTargetAdvPerInstanceBounded {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (nIO : ℕ)
    {X : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hBh : BhTargetAdvPerInstanceBounded S X b qStart qs)
    (hFit : AllGameQueriesFit nIO X) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO X := by
  intro qDR qTot counts
  have hKiMin : ∀ (f : KeyIndQuery S → Bool) (m : ℕ),
      IsQueryBoundP X (fun q => bhClassifyTarget f (fun _ => false) (fun _ => false) q = true) m →
      IsQueryBoundP X (fun q => bhClassifyTarget f (fun _ => false) (fun _ => false) q = true)
        (min m b.q_total) := fun f m hm => by
    by_cases hle : m ≤ b.q_total
    · rwa [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega)]
      exact isQueryBoundP_mono_pred X (fun q hq => by
        rcases q with _ | ((_ | _) | _) <;>
          simp [bhClassifyTarget, CryptoVerification.E2E.bhClassifyTargetOnly] at hq ⊢) hBh.tot
  refine ⟨isQueryBoundP_mono_pred X (fun q hq => by rcases q with _ | _ <;> simp [ReductionDsl.isGameQuery] at hq ⊢) hBh.isGameQuery_bound,
    fun k => ?_, hFit⟩
  fin_cases k
  · have h012 := isQueryBoundP_add_of_or X (fun _ hq => hq)
      (isQueryBoundP_add_of_or X (fun _ hq => hq) (hKiMin _ _ hBh.on) hBh.start) hBh.dr
    refine isQueryBoundP_mono_pred X (fun q hq => ?_) h012
    rcases q with _ | ((kq | _) | ⟨_, _⟩)
    · simp [isGameKind] at hq
    · cases kq <;> simp [isGameKind, prefixWire, CryptoVerification.E2E.RAM.bhGame,
        MainSecurity.nativeGameCodecR, MainSecurity.nativeGameCodec, bhQueryKind,
        bhClassifyTarget, CryptoVerification.E2E.bhClassifyTargetOnly] at hq ⊢
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  · refine isQueryBoundP_mono_pred X (fun q hq => ?_) (hKiMin _ _ hBh.ro)
    rcases q with _ | ((kq | _) | ⟨_, _⟩)
    · simp [isGameKind] at hq
    · cases kq <;> simp [isGameKind, prefixWire, CryptoVerification.E2E.RAM.bhGame,
        MainSecurity.nativeGameCodecR, MainSecurity.nativeGameCodec, bhQueryKind,
        bhClassifyTarget, CryptoVerification.E2E.bhClassifyTargetOnly] at hq ⊢
    all_goals simp [isGameKind, prefixWire, CryptoVerification.E2E.RAM.bhGame,
      MainSecurity.nativeGameCodecR, MainSecurity.nativeGameCodec, bhQueryKind] at hq

@[expose] def bhCapSpecs {S : Setup} {ℓ : ℕ} (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (nIO : ℕ) :
    List (((BhG S ℓ).Domain → Bool) × ℕ) :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let insts := (List.range qStart).map fun j =>
    (bhPredOnly (S := S) (ℓ := ℓ) (fun _ => false) (fun _ => false) (fun i => i == j), qs j)
  (fun t : (BhG S ℓ).Domain => decide (nIO < (BitCodec.encode t).length), 0) ::
  (bhPredOnly (fun kq => kq matches .roQuery _) (fun _ => false) (fun _ => false), b.q_ro) ::
  (bhPredOnly (fun kq => kq matches .initiateOPK .. || kq matches .initiateNoOPK ..)
    (fun _ => false) (fun _ => false), S.N_send_tot) ::
  (bhPredOnly (fun kq => kq matches .acceptOPK .. || kq matches .acceptNoOPK ..)
    (fun _ => false) (fun _ => false), S.N_recv_tot) ::
  (bhPredOnly (fun _ => true) (fun _ => false) (fun _ => false), b.q_total) ::
  (bhPredOnly (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false), b.q_on) ::
  (bhPredOnly (fun _ => false) (fun _ => true) (fun _ => false), S.N_send_tot) ::
  (bhPredOnly (fun _ => false) (fun _ => true) (fun _ => false), qStart) ::
  (bhPredOnly (fun _ => false) (fun _ => false) (fun _ => true), qDR) :: insts

/-- Wrap `B_raw` agreeing with `B_A` under `deqOnAnsPred P_bh` into `B_cap` satisfying
`BhTargetAdvPerInstanceBounded`, `AdvGameBounded`, `eqOnAnsPred`, and `deqOnAnsPred`. -/
@[expose] def mkBCap {S : Setup} {ℓ : ℕ} (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (nIO : ℕ)
    (B_raw : OracleComp (unifSpec + BhG S ℓ) Bool) :
    OracleComp (unifSpec + BhG S ℓ) Bool :=
  abortCapsFold false (bhCapSpecs (S := S) (ℓ := ℓ) b qStart qs nIO) B_raw

theorem mkBCap_spec {Pt : Type} [BitCodec Pt]
    (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (nIO : ℕ)
    {B_A B_raw : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hFitA : AllGameQueriesFit nIO B_A)
    (hDeq :
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
      deqOnAnsPred (spec := BhG S ℓ)
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        B_A B_raw) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    let P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
      fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let B_cap := mkBCap b qStart qs nIO B_raw
    BhTargetAdvPerInstanceBounded S B_cap b qStart qs ∧
    AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO B_cap ∧
    eqOnAnsPred P_bh B_cap B_raw ∧
    deqOnAnsPred P_bh B_A B_cap := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  let P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
    fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
  have hNE : ∀ q : (BhG S ℓ).Domain, ∃ a, P_bh q a := fun q => ⟨bhDfltWF S ℓ q, bhDfltWF_short_and_wf w S ℓ q⟩
  have liftP : ∀ fKi fCtl fSm m,
      IsQueryBoundP B_A (fun q => bhClassifyTarget fKi fCtl fSm q = true) m →
      IsQueryBoundP (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B_raw)
        (fun q => liftPred (bhPredOnly fKi fCtl fSm) q = true) m := fun fKi fCtl fSm m hBA =>
    isQueryBoundP_restrictAnsPred_of_deqOnAnsPred hNE hDeq
      (isQueryBoundP_mono_pred B_A (fun q hq => by rwa [liftPred_bhPredOnly_eq] at hq) hBA)
  have hAllCaps : ∀ pb ∈ bhCapSpecs (S := S) (ℓ := ℓ) b qStart qs nIO,
      IsQueryBoundP (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B_raw)
        (fun q => liftPred pb.1 q = true) pb.2 := by
    intro pb hMem; unfold bhCapSpecs at hMem
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨k, hk, rfl⟩
    · exact isQueryBoundP_restrictAnsPred_of_deqOnAnsPred hNE hDeq ((allGameQueriesFit_iff_noLong nIO B_A).1 hFitA)
    · exact liftP _ _ _ _ hBh.ro
    · exact liftP _ _ _ _ hBh.send
    · exact liftP _ _ _ _ hBh.recv
    · exact liftP _ _ _ _ hBh.tot
    · exact liftP _ _ _ _ hBh.on
    · exact liftP _ _ _ _ hBh.ctl
    · exact liftP _ _ _ _ hBh.start
    · exact liftP _ _ _ _ hBh.dr
    · exact liftP _ _ _ _ (hBh.inst k hk)
  obtain ⟨hEq, hBnds⟩ := abortCapsFold_props P_bh false (bhCapSpecs b qStart qs nIO) B_raw hAllCaps
  have mkBnd : ∀ fKi fCtl fSm m,
      (bhPredOnly (S := S) (ℓ := ℓ) fKi fCtl fSm, m) ∈ bhCapSpecs b qStart qs nIO →
      IsQueryBoundP (mkBCap b qStart qs nIO B_raw) (fun q => bhClassifyTarget fKi fCtl fSm q = true) m :=
    fun fKi fCtl fSm m hMem => isQueryBoundP_mono_pred _
      (fun q hq => by rw [liftPred_bhPredOnly_eq]; exact hq) (hBnds _ hMem)
  have hBhCap : BhTargetAdvPerInstanceBounded S (mkBCap b qStart qs nIO B_raw) b qStart qs :=
    { ro := mkBnd _ _ _ _ (by unfold bhCapSpecs; repeat (first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem))
      send := mkBnd _ _ _ _ (by unfold bhCapSpecs; repeat (first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem))
      recv := mkBnd _ _ _ _ (by unfold bhCapSpecs; repeat (first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem))
      tot := mkBnd _ _ _ _ (by unfold bhCapSpecs; repeat (first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem))
      on := mkBnd _ _ _ _ (by unfold bhCapSpecs; repeat (first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem))
      ctl := mkBnd _ _ _ _ (by unfold bhCapSpecs; repeat (first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem))
      start := mkBnd _ _ _ _ (by unfold bhCapSpecs; repeat (first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem))
      dr := mkBnd _ _ _ _ (by unfold bhCapSpecs; repeat (first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem))
      inst := fun k hk => mkBnd _ _ _ _ (by
        unfold bhCapSpecs; simp only [List.mem_cons, List.mem_map, List.mem_range]
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨k, hk, rfl⟩) }
  have hFitCap : AllGameQueriesFit nIO (mkBCap b qStart qs nIO B_raw) :=
    (allGameQueriesFit_iff_noLong nIO _).2
      (hBnds (fun t => decide (nIO < (BitCodec.encode t).length), 0) (by unfold bhCapSpecs; exact List.mem_cons_self ..))
  exact ⟨hBhCap,
    advGameBounded_of_bhTargetAdvPerInstanceBounded (Pt := Pt) S ℓ b qStart qs nIO hBhCap hFitCap,
    hEq, hDeq.trans (deqOnAnsPred.of_eqOnAnsPred hEq.symm)⟩

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap
