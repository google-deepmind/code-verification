/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma9

/-!
# Shifted-Paper Hop 1 Engine and `Δ = 2 + 1` Bound

Provides the shared shifted-paper Lemma 9 step engine (used by both `Δ = 2 + 1` here and `Δ = 2`
in `DeliverForgePaperDir2`) and proves `lemma9_df_shifted_paper`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory OracleComp OracleSpec

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction
open CryptoGames.SM.Construction.AuthL9 CryptoGames.SM.Construction.DeliverForge.AuthL9DF

section AuthL9ShiftedPaper

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

@[expose] def Doomed4ShiftedStrong {St Msg C : Type} (l tStar : ℕ) (s : GameState St Msg C) : Prop :=
  1 ≤ l ∧ l < tStar ∧ l - 1 ∉ s.leaks ∧
    l ≤ min (s.epoch .A) (s.epoch .B) ∧ l < max (s.epoch .A) (s.epoch .B)

@[expose] def DoomedAuthShiftedK4Free {St Msg C : Type} (l tStar : ℕ) (s : GameState St Msg C) : Prop :=
  Doomed1 (some (l - 1)) tStar s ∨ Doomed2 tStar s ∨
    Doomed3 (some (l - 1)) tStar s ∨ Doomed4ShiftedStrong l tStar s

theorem doomedAuthShiftedK4Free_not_win {St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (Δ l tStar : ℕ) (s : GameState St Msg C) (hd : DoomedAuthShiftedK4Free l tStar s) :
    (s.win && authLosingConditionsAvoided Δ (some (l - 1)) tStar s) = false :=
  doomedAuthShifted_not_win Δ l tStar s
    (hd.imp_right (Or.imp_right (Or.imp_right fun ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨h1, h2, h3, by omega, by omega, fun _ => by omega⟩)))

theorem doomed_recv_accept_or_win_gen {St Msg C : Type}
    {P : GameState St Msg C → Prop} {s s' : GameState St Msg C} {Q : Party}
    {u : Option (RecvResult Msg)} {st' : St} {t' i' : ℕ} {m' : Msg}
    {qepSkip : Prop} [Decidable qepSkip] {triv full : Bool}
    (hAcc : P s → P (s.accept Q st' ⟨Q.other, t', i'⟩))
    (hWin : triv = false → full = true → P s → P { s with win := true })
    (hd : P s)
    (hmem : (u, s') ∈ support ((
      if qepSkip then (pure (some .rejected) : StateT (GameState St Msg C) ProbComp (Option (RecvResult Msg)))
      else
        if triv then do set (s.accept Q st' ⟨Q.other, t', i'⟩); pure (some (.accepted t' i' (some m')))
        else if full then do set { s with win := true }; pure (some .rejected)
        else pure (some .rejected)).run s)) :
    P s' := by
  by_cases hq : qepSkip
  · simp only [hq, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
    rw [hmem.2]; exact hd
  · simp only [hq, ↓reduceIte] at hmem
    by_cases htr : triv = true
    · simp only [htr, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
        support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2]; exact hAcc hd
    · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hmem
      by_cases hf : full = true
      · simp only [hf, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
          support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
        rw [hmem.2]; exact hWin (Bool.eq_false_iff.mpr htr) hf hd
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
          support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
        rw [hmem.2]; exact hd

theorem doomed_oracleImplShifted_gen {Key St Msg Coins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ l qep tStar : ℕ)
    (injImpl : QueryImpl ((Party × C) →ₒ Option (RecvResult Msg)) (StateT (GameState St Msg C) ProbComp))
    (P : GameState St Msg C → Prop)
    (hTr : ∀ {s s₁ : GameState St Msg C} {Q : Party} {bad : Bool} {st' : St} {r : Record Msg C},
      s.win = false → P s → s.epMgmt Δ qep Q bad = some s₁ →
      r.pos.epoch = s₁.epoch Q → P (s₁.record Δ Q st' r false))
    (hAcc : ∀ {s : GameState St Msg C} {Q : Party} {st' : St} {pos : Pos},
      P s → P (s.accept Q st' pos))
    (hInj : ∀ {Q : Party} {c : C} {s s' : GameState St Msg C} {u : Option (RecvResult Msg)},
      P s → (u, s') ∈ support ((injImpl (Q, c)).run s) → P s')
    (hCorr : ∀ {s : GameState St Msg C} {Q : Party},
      s.win = false → P s → P (afterCorrShifted l s Q))
    (t : (unifSpec + spec St Msg Coins C).Domain)
    {s s' : GameState St Msg C} {u : (unifSpec + spec St Msg Coins C).Range t}
    (hd : P s)
    (hmem : (u, s') ∈ support
      ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GameState St Msg C) ProbComp) +
        (((((transmitImpl sm Δ qep + challImpl sm Δ qep (Config.auth tStar)) +
          deliverImpl sm (Config.auth tStar)) + injImpl) +
          corrImplShiftedPaper (St := St) (Msg := Msg) (C := C) l) : QueryImpl (spec St Msg Coins C) (StateT (GameState St Msg C) ProbComp)))
        t).run s)) :
    P s' := by
  rcases t with n | ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q)
  · simp only [QueryImpl.add_apply, QueryImpl.liftTarget] at hmem
    rw [(mem_support_liftProb hmem).2]; exact hd
  · simp only [QueryImpl.add_apply] at hmem; dsimp only [transmitImpl] at hmem
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    by_cases hw : s.win = true
    · simp only [hw, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2]; exact hd
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
      rcases hmem with ⟨⟨⟨coins, bad⟩, s₀⟩, h₀, hmem⟩
      rw [(mem_support_liftProb h₀).2] at hmem; dsimp only at hmem
      cases hep : s.epMgmt Δ qep Q bad with
      | none =>
        simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
        rw [hmem.2]; exact hd
      | some s₁ =>
        simp only [hep, StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
          support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
        rw [hmem.2]; exact hTr (Bool.eq_false_iff.mpr hw) hd hep rfl
  · simp only [QueryImpl.add_apply] at hmem; dsimp only [challImpl, Config.auth] at hmem
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    by_cases hw : s.win = true
    · simp only [hw, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2]; exact hd
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
      rcases hmem with ⟨⟨⟨coins, bad⟩, s₀⟩, h₀, hmem⟩
      rw [(mem_support_liftProb h₀).2] at hmem; dsimp only at hmem
      cases hep : s.epMgmt Δ qep Q bad <;>
        simp only [hep, Bool.not_false, Bool.or_true, ↓reduceIte, StateT.run_pure,
          support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem <;> (rw [hmem.2]; exact hd)
  · simp only [QueryImpl.add_apply] at hmem; dsimp only [deliverImpl, Config.auth] at hmem
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    by_cases hw : s.win = true
    · simp only [hw, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2]; exact hd
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hmem
      cases hin : s.inTransit Q.other c with
      | none =>
        simp only [hin, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
        rw [hmem.2]; exact hd
      | some r =>
        simp only [hin] at hmem
        cases hrcv : sm.receive (s.st Q) c with
        | none =>
          simp only [hrcv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
          rw [hmem.2]; exact hd
        | some res =>
          rcases res with ⟨st', t', i', m'⟩
          simp only [hrcv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_set, pure_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
          rw [hmem.2]; exact hAcc hd
  · exact hInj hd hmem
  · simp only [QueryImpl.add_apply] at hmem; dsimp only [corrImplShiftedPaper] at hmem
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split_ifs at hmem with hcond
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2]; exact hd
    · simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
        support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2]
      exact hCorr (by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hcond; exact hcond.1) hd

theorem doomed_simulateQ_DF_gen {St Msg Coins : Type}
    [DecidableEq Msg] [SampleableType Coins]
    (implSpec : QueryImpl (spec St Msg Coins (Header T × E))
      (StateT (GameState St Msg (Header T × E)) ProbComp))
    (implDF : QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (RecvResult Msg))
      (StateT (GameState St Msg (Header T × E)) ProbComp))
    (P : GameState St Msg (Header T × E) → Prop)
    (h0 : ∀ (t : (unifSpec + spec St Msg Coins (Header T × E)).Domain)
      {s s' : GameState St Msg (Header T × E)} {u},
      P s → (u, s') ∈ support
        ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GameState St Msg (Header T × E)) ProbComp) +
          implSpec) t).run s) → P s')
    (hDF : ∀ (q : Party × (Header T × E) × (Header T × E))
      {s s' : GameState St Msg (Header T × E)} {u},
      P s → (u, s') ∈ support ((implDF q).run s) → P s')
    {α : Type} (oa : AdversaryCompDF St Msg Coins (Header T × E) α) :
    ∀ {s s' : GameState St Msg (Header T × E)} {a : α},
      P s →
      (a, s') ∈ support ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GameState St Msg (Header T × E)) ProbComp) +
          (implSpec + implDF)) oa).run s) →
      P s' := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s s' a' hd hmem
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
    rw [hmem.2]; exact hd
  | query_bind t k ih =>
    intro s s' a' hd hmem
    rw [simulateQ_query_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨u, s₁⟩, h₁, h₂⟩
    rcases t with n | (q | qdf)
    · simp only [QueryImpl.add_apply] at h₁
      exact ih u (h0 (.inl n) hd (by simp only [QueryImpl.add_apply]; exact h₁)) h₂
    · simp only [QueryImpl.add_apply] at h₁
      exact ih u (h0 (.inr q) hd (by simp only [QueryImpl.add_apply]; exact h₁)) h₂
    · simp only [QueryImpl.add_apply] at h₁
      exact ih u (hDF qdf hd h₁) h₂

private theorem doomedAuthShiftedK4Free_epMgmt {St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    {qep l tStar : ℕ} {s s₁ : GameState St Msg C} {P : Party} {bad : Bool}
    (hd : DoomedAuthShiftedK4Free l tStar s) (hep : s.epMgmt (2 + 1) qep P bad = some s₁) :
    DoomedAuthShiftedK4Free l tStar s₁ := by
  unfold GameState.epMgmt at hep
  split_ifs at hep with hs hq1 hb hq2
  · injection hep with hep; subst hep
    have hA := update_epoch_ge s.epoch P .A (s.epoch P + 1) (by omega)
    have hB := update_epoch_ge s.epoch P .B (s.epoch P + 1) (by omega)
    rcases hd with h1 | ⟨hw, ⟨m, hm, htm⟩, htr⟩ | h3 | ⟨hl1, hlt, hnl, hmin, hmax⟩
    · exact Or.inl (doomed1_of_leaks_sub h1 fun x hx => by simp [GameState.leak, List.mem_cons, hx])
    · exact Or.inr (Or.inl ⟨hw, ⟨maxOpt s.tL (s.epoch P + 1), rfl, le_trans htm (le_maxOpt_left hm _)⟩, htr⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · refine Or.inr (Or.inr (Or.inr ⟨hl1, hlt, ?_, by dsimp only [GameState.leak]; omega,
        by dsimp only [GameState.leak]; omega⟩))
      simp only [GameState.leak, List.mem_cons, not_or]
      have hP : l ≤ s.epoch P := by cases P <;> omega
      have := le_maxOpt_right s.tL (s.epoch P + 1)
      exact ⟨by omega, hnl⟩
  · injection hep with hep; subst hep
    have hA := update_epoch_ge s.epoch P .A (s.epoch P + 1) (by omega)
    have hB := update_epoch_ge s.epoch P .B (s.epoch P + 1) (by omega)
    rcases hd with h1 | h2 | h3 | ⟨hl1, hlt, hnl, hmin, hmax⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr ⟨hl1, hlt, hnl, by dsimp only; omega, by dsimp only; omega⟩))
  · injection hep with hep; subst hep; exact hd

private theorem doomedAuthShiftedK4Free_record {St Msg C : Type} {l tStar : ℕ}
    {s : GameState St Msg C} (P : Party) (st' : St) (r : Record Msg C) (isChall : Bool)
    (hr : r.pos.epoch = s.epoch P) (hd : DoomedAuthShiftedK4Free l tStar s) :
    DoomedAuthShiftedK4Free l tStar (s.record (2 + 1) P st' r isChall) := by
  rcases hd with h1 | ⟨hw, ⟨m, hm, htm⟩, htr⟩ | h3 | h4
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨hw, ⟨m, hm, htm⟩, fun r' hr' heq => ?_⟩)
    simp only [GameState.record, List.mem_cons] at hr' ⊢
    rcases hr' with rfl | hr'
    · have hsafe : s.safeCh (2 + 1) P = false := by
        simp only [GameState.safeCh, healedBy, hm, ← hr, heq, decide_eq_false_iff_not]; omega
      simp [hsafe]
    · have hmem := htr r' hr' heq; split_ifs <;> simp [hmem]
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

private theorem doomedAuthShiftedK4Free_accept {St Msg C : Type} {l tStar : ℕ}
    {s : GameState St Msg C} (P : Party) (st' : St) (pos : Pos)
    (hd : DoomedAuthShiftedK4Free l tStar s) :
    DoomedAuthShiftedK4Free l tStar (s.accept P st' pos) := by
  have hA := update_epoch_ge s.epoch P .A (max (s.epoch P) pos.epoch) (Nat.le_max_left _ _)
  have hB := update_epoch_ge s.epoch P .B (max (s.epoch P) pos.epoch) (Nat.le_max_left _ _)
  rcases hd with h1 | ⟨hw, ⟨m, hm, htm⟩, htr⟩ | h3 | ⟨hl1, hlt, hnl, hmin, hmax⟩
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨hw, ⟨m, hm, htm⟩, fun r hr heq => ?_⟩)
    simp only [GameState.accept, GameState.delete, List.mem_filter] at hr ⊢
    exact ⟨htr r hr.1 heq, hr.2⟩
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr ⟨hl1, hlt, hnl,
      by dsimp only [GameState.accept, GameState.delete]; omega,
      by dsimp only [GameState.accept, GameState.delete]; omega⟩))

private theorem doomedAuthShiftedK4Free_afterCorrShifted {St Msg C : Type}
    [DecidableEq Msg] [DecidableEq C] {l tStar : ℕ}
    {s : GameState St Msg C} (P : Party) (hd : DoomedAuthShiftedK4Free l tStar s) :
    DoomedAuthShiftedK4Free l tStar (afterCorrShifted l s P) := by
  rcases hd with h1 | ⟨hw, ⟨m, hm, htm⟩, htr⟩ | h3 | ⟨hl1, hlt, hnl, hmin, hmax⟩
  · exact Or.inl (doomed1_of_leaks_sub h1 fun x hx => by
      simp [afterCorrShifted, GameState.leak, List.mem_cons, hx])
  · refine Or.inr (Or.inl ⟨hw, ⟨_, rfl, le_trans htm (le_maxOpt_left hm _)⟩, fun r hr heq => ?_⟩)
    simp only [afterCorrShifted, GameState.leak, List.mem_append] at hr ⊢
    exact Or.inr (htr r hr heq)
  · exact Or.inr (Or.inr (Or.inl (doomed3_of_corrs_sub h3 fun x hx => by
      simp [afterCorrShifted, List.mem_cons, hx])))
  · have hnot : ¬(max (s.epoch .A) (s.epoch .B) = l ∧ s.epoch P + 1 ≤ l) := by omega
    rw [afterCorrShifted_eq_afterCorr_of_not l s P hnot]
    refine Or.inr (Or.inr (Or.inr ⟨hl1, hlt, fun hm => ?_, hmin, hmax⟩))
    simp only [GameState.afterCorr, GameState.leak, List.mem_cons] at hm
    rcases hm with heq | hm
    · have := AuthL9.le_maxOpt_right s.tL (max (s.epoch .A) (s.epoch .B)); omega
    · exact hnl hm

private theorem doomedAuthShiftedK4Free_win_of_not_triv {St Msg C : Type}
    [DecidableEq Msg] [DecidableEq C] {l tStar : ℕ}
    {s : GameState St Msg C} {Q : Party} {t' i' : ℕ}
    (htr : s.trivial (2 + 1) ⟨Q.other, t', i'⟩ = false)
    (hfull : (Config.auth (Msg := Msg) tStar).injectFull t' = true)
    (hd : DoomedAuthShiftedK4Free l tStar s) :
    DoomedAuthShiftedK4Free l tStar { s with win := true } := by
  simp only [Config.auth, beq_iff_eq] at hfull
  rcases hd with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact False.elim (by rw [doomed2_trivial_tStar (by omega) h2 ⟨Q.other, t', i'⟩ hfull] at htr; cases htr)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

private theorem doomedAuthShiftedK4Free_simulateQ_DF {Key St Msg Coins : Type}
    [DecidableEq Msg] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins (Header T × E)) (l qep tStar : ℕ)
    {α : Type} (oa : AdversaryCompDF St Msg Coins (Header T × E) α) :
    ∀ {s s' : GameState St Msg (Header T × E)} {a : α},
      DoomedAuthShiftedK4Free l tStar s →
      (a, s') ∈ support
        ((simulateQ
          (fullImplBaseDFShiftedPaper sm (2 + 1) l qep sameHdrScheme (Config.auth tStar))
          oa).run s) →
      DoomedAuthShiftedK4Free l tStar s' :=
  doomed_simulateQ_DF_gen
    (oracleImplShiftedPaper sm (2 + 1) l qep (Config.auth tStar))
    (deliverForgeBaseImpl sm (2 + 1) qep sameHdrScheme (Config.auth tStar))
    (DoomedAuthShiftedK4Free l tStar)
    (fun t => doomed_oracleImplShifted_gen sm (2 + 1) l qep tStar
      (injectImpl sm (2 + 1) qep (Config.auth tStar)) (DoomedAuthShiftedK4Free l tStar)
      (fun _ hd hep hr => doomedAuthShiftedK4Free_record _ _ _ false hr (doomedAuthShiftedK4Free_epMgmt hd hep))
      (fun hd => doomedAuthShiftedK4Free_accept _ _ _ hd)
      (fun {Q c s s' u} hd hmem => by
        dsimp only [injectImpl] at hmem; rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
        split_ifs at hmem with hcond
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
          rw [hmem.2]; exact hd
        · cases hrcv : sm.receive (s.st Q) c with
          | none =>
            simp only [hrcv, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
            rw [hmem.2]; exact hd
          | some res =>
            rcases res with ⟨st', t', i', m'⟩; rw [hrcv] at hmem; dsimp only at hmem
            exact doomed_recv_accept_or_win_gen (doomedAuthShiftedK4Free_accept Q st' ⟨Q.other, t', i'⟩)
              (doomedAuthShiftedK4Free_win_of_not_triv) hd hmem)
      (fun _ hd => doomedAuthShiftedK4Free_afterCorrShifted _ hd) t)
    (fun ⟨P, c, c'⟩ {s s' u} hd hmem => by
      dsimp only [deliverForgeBaseImpl] at hmem; rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem with hw
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
        rw [hmem.2]; exact hd
      · cases hin : s.inTransit P.other c with
        | none =>
          simp only [hin, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
          rw [hmem.2]; exact hd
        | some r =>
          rw [hin] at hmem; dsimp only at hmem
          split_ifs at hmem with hguard
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
            rw [hmem.2]; exact hd
          · cases hrcv : sm.receive (s.st P) c' with
            | none =>
              simp only [hrcv, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
              rw [hmem.2]; exact hd
            | some res =>
              rcases res with ⟨st', t', i', m'⟩; rw [hrcv] at hmem; dsimp only at hmem
              exact doomed_recv_accept_or_win_gen (doomedAuthShiftedK4Free_accept P st' ⟨P.other, t', i'⟩)
                (doomedAuthShiftedK4Free_win_of_not_triv) hd hmem) oa

local notation "ASpecDF" =>
  unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

@[expose] def runLDFShiftedGen
    (implL : QueryImpl (ASpecDF) (StateT (GameState (PartyState Γ T Sig SS RS) M (Header T × E)) ProbComp))
    (outL : GameState (PartyState Γ T Sig SS RS) M (Header T × E) → Bool) {α : Type}
    (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)) : ProbComp Bool :=
  ((simulateQ implL oa).run s) >>= fun res => pure (outL res.2)

@[expose] def runRDFShiftedGen (cka : CKAScheme KC Γ CCoins T I) (l : ℕ)
    (implR : QueryImpl (ASpecDF)
      (StateT (EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I))
        (OracleComp (unifSpec + CKA.spec Γ CCoins T I))))
    (outR : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I) → Bool)
    {α : Type}
    (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I))
    (sc : CKA.GameState Γ T) : ProbComp Bool :=
  ((simulateQ
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
      CKA.oracleImpl cka 1 (l + 1))
    ((simulateQ implR oa).run es)).run sc) >>= fun res => pure (outR res.1.2)

@[expose] def runLDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l tStar : ℕ) {α : Type}
    (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)) : ProbComp Bool :=
  ((simulateQ
    (fullImplBaseDFShiftedPaper (scheme cka prng fs lam) (2 + 1) l qep sameHdrScheme
      (Config.auth tStar))
    oa).run s) >>= fun res => pure (res.2.win && authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar res.2)

@[expose] def runRDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep l tStar : ℕ) {α : Type}
    (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I))
    (sc : CKA.GameState Γ T) : ProbComp Bool :=
  ((simulateQ
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
      CKA.oracleImpl cka 1 (l + 1))
    ((simulateQ
      (implEDFShiftedPaper l (hooksCKAShifted cka prng fs l tStar)
        (2 + 1) qep fs.maxSkip (Config.auth tStar) ⟨true, some (l - 1), tStar⟩)
      oa).run es)).run sc) >>=
    fun res => pure (authOut (2 + 1) ⟨true, some (l - 1), tStar⟩ res.1.2)

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType K] in
theorem runRDFShiftedPaper_pure (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep l tStar : ℕ) {α : Type} (a : α)
    (es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I))
    (sc : CKA.GameState Γ T) :
    runRDFShiftedPaper cka prng fs qep l tStar (pure a) es sc =
      pure (authOut (2 + 1) ⟨true, some (l - 1), tStar⟩ es) := by
  simp [runRDFShiftedPaper]

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType K] in
theorem runRDFShiftedPaper_query_bind (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep l tStar : ℕ)
    {α : Type} (t : (ASpecDF).Domain)
    (k : (ASpecDF).Range t →
      AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I))
    (sc : CKA.GameState Γ T) :
    runRDFShiftedPaper cka prng fs qep l tStar (query (spec := ASpecDF) t >>= k) es sc =
      (((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
          CKA.oracleImpl cka 1 (l + 1))
        ((implEDFShiftedPaper l (hooksCKAShifted cka prng fs l tStar)
          (2 + 1) qep fs.maxSkip (Config.auth tStar) ⟨true, some (l - 1), tStar⟩ t).run es)).run sc)
        >>= fun res => runRDFShiftedPaper cka prng fs qep l tStar (k res.1.1) res.1.2 res.2) := by
  simp [runRDFShiftedPaper, StateT.run_bind]

omit [SampleableType CCoins] in
theorem abort_simulateQ_DFShiftedPaper {Γv Sv SSv RSv HS : Type} {ι : Type}
    {tspec : OracleSpec.{0, 0} ι} {S : Type}
    (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (tImpl : QueryImpl tspec (StateT S ProbComp))
    {α : Type} (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α) :
    ∀ {es es' : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS} {sc sc' : S} {a : α},
      es.abort = true →
      ((a, es'), sc') ∈ support ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) + tImpl)
        ((simulateQ (implEDFShiftedPaper l hk Δ qep maxSkip cfg π) oa).run es)).run sc) →
      es'.abort = true := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro es es' sc sc' a' hab hmem
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
    rw [hmem.1.2]; exact hab
  | query_bind t k ih =>
    intro es es' sc sc' a' hab hmem
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨⟨u, es₁⟩, sc₁⟩, h₁, h₂⟩
    rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · dsimp only [implEDFShiftedPaper, coinsE, HAdd.hAdd, Add.add, QueryImpl.add] at h₁
      simp only [StateT.run_lift, simulateQ_bind, QueryImpl.liftTarget,
        simulateQ_pure, StateT.run_bind, StateT.run_pure, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h₁
      rcases h₁ with ⟨_, _, ⟨_, rfl⟩, rfl⟩
      exact ih u hab h₂
    all_goals
      dsimp only [implEDFShiftedPaper, transmitE, challE, deliverE, injectE, corrEShiftedPaper,
        deliverForgeE, HAdd.hAdd, Add.add, QueryImpl.add] at h₁
      simp only [hab, Bool.true_or, ↓reduceIte,
        StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
        simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h₁
      rw [← h₁.1.2] at hab
      exact ih u hab h₂

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType K] in
theorem evalDist_runRDFShiftedPaper_eq_pure_false_of_abort
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep l tStar : ℕ)
    {α : Type} (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I))
    (sc : CKA.GameState Γ T)
    (hab : es.abort = true) :
    𝒟[runRDFShiftedPaper cka prng fs qep l tStar oa es sc] =
      𝒟[(pure false : ProbComp Bool)] := by
  apply evalDist_bind_eq_pure_false
  rintro ⟨⟨a, es'⟩, sc'⟩ hmem
  have hab' : es'.abort = true :=
    abort_simulateQ_DFShiftedPaper l (hooksCKAShifted cka prng fs l tStar)
      (2 + 1) qep fs.maxSkip (Config.auth tStar) ⟨true, some (l - 1), tStar⟩
      (CKA.oracleImpl cka 1 (l + 1)) oa hab hmem
  simp [authOut, hab']

omit [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K] in
theorem doomed12_of_leakDoom_epMgmt_core {Δ l tStar : ℕ} (hΔ : 1 ≤ Δ)
    {s₁ g0 : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E)}
    {sc : CKA.GameState Γ T} {P : Party}
    (hwin1 : s₁.win = false) (htr1 : s₁.trans = g0.trans)
    (htL1 : s₁.tL = none → s₁.leaks = [])
    (htL2 : ∀ m', s₁.tL = some m' → m' ∈ s₁.leaks ∧ ∀ x ∈ s₁.leaks, x ≤ m')
    (htrans : ∀ r' ∈ g0.trans, r'.pos.sender.sendsIn r'.pos.epoch = true ∧
      r'.pos.epoch ≤ g0.epoch r'.pos.sender)
    (hld : (Policy.mk true (some (l - 1)) tStar).leakDoom g0 s₁ = true)
    (st' : PartyState Γ T Sig SS RS) (m : M) (c : Header T × E) (isChall : Bool) :
    let sOut := (AuthL9.realGS sc s₁).record Δ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ isChall
    Doomed1 (some (l - 1)) tStar sOut ∨ Doomed2 tStar sOut := by
  unfold Policy.leakDoom at hld
  rw [Bool.or_eq_true] at hld
  rcases hld with h1 | h2
  · left; simpa [AuthL9.Doomed1, GameState.record, AuthL9.realGS] using h1
  · right
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h2
    rcases h2 with ⟨⟨x, hx, htle⟩, hlt⟩
    cases hstL : s₁.tL with
    | none => rw [htL1 hstL] at hx; nomatch hx
    | some m' =>
      have hm' : tStar ≤ m' := le_trans htle ((htL2 m' hstL).2 x hx)
      refine ⟨by simp [GameState.record, AuthL9.realGS, hwin1],
        ⟨m', by simp [GameState.record, AuthL9.realGS, hstL], hm'⟩, fun r' hr' hrt => ?_⟩
      simp only [GameState.record, List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · dsimp only at hrt
        have hsafe : (AuthL9.realGS sc s₁).safeCh Δ P = false := by
          simp only [GameState.safeCh, AuthL9.realGS, hstL, hrt, healedBy, decide_eq_false_iff_not]; omega
        simp [GameState.record, hsafe]
      · exfalso; simp only [AuthL9.realGS, htr1] at hr'
        obtain ⟨hsnd_s, hle⟩ := htrans r' hr'
        have hsnd : r'.pos.sender = Party.senderOf tStar :=
          AuthL9.eq_senderOf_of_sendsIn (by rw [← hrt]; exact hsnd_s)
        rw [hrt, hsnd] at hle; omega

omit [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K] in
theorem doomed123_of_corr_doom_core {l tStar : ℕ}
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {g0 : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E)}
    {sc : CKA.GameState Γ T}
    (hs_eq : s = AuthL9.realGS sc g0) (hwin : g0.win = false)
    (htL_none : g0.tL = none → g0.leaks = [])
    (htL_some : ∀ m₀, g0.tL = some m₀ → m₀ ∈ g0.leaks ∧ ∀ x ∈ g0.leaks, x ≤ m₀)
    (htrans : ∀ r' ∈ g0.trans, r'.pos.sender.sendsIn r'.pos.epoch = true ∧
      r'.pos.epoch ≤ g0.epoch r'.pos.sender)
    {P : Party}
    (hd : ((Policy.mk true (some (l - 1)) tStar).leakDoom g0 (afterCorrShifted l g0 P) ||
      (Policy.mk true (some (l - 1)) tStar).corrDoom g0 P) = true) :
    Doomed1 (some (l - 1)) tStar (afterCorrShifted l s P) ∨
      Doomed2 tStar (afterCorrShifted l s P) ∨
      Doomed3 (some (l - 1)) tStar (afterCorrShifted l s P) := by
  rw [Bool.or_eq_true] at hd
  rcases hd with hld | hcd
  · unfold Policy.leakDoom at hld; rw [Bool.or_eq_true] at hld
    rcases hld with h1 | h2
    · left; rw [hs_eq]
      simpa [AuthL9.Doomed1, afterCorrShifted, GameState.leak, AuthL9.realGS] using h1
    · right; left
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h2
      rcases h2 with ⟨⟨x, hx, htle⟩, hlt⟩
      rw [hs_eq]
      let e_leak := if max (g0.epoch .A) (g0.epoch .B) = l ∧ g0.epoch P + 1 ≤ l
        then l - 1 else max (g0.epoch .A) (g0.epoch .B)
      let m' := maxOpt g0.tL e_leak
      have hm' : tStar ≤ m' := by
        simp only [afterCorrShifted, GameState.leak, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact htle
        · cases hstL : g0.tL with
          | none => rw [htL_none hstL] at hx; nomatch hx
          | some m₀ => have hle := (htL_some m₀ hstL).2 x hx; simp only [m', maxOpt, hstL]; omega
      refine ⟨by simp [afterCorrShifted, GameState.leak, AuthL9.realGS, hwin],
        ⟨m', by simp [afterCorrShifted, GameState.leak, AuthL9.realGS, m', e_leak], hm'⟩,
        fun r' hr' hrt => ?_⟩
      simp only [afterCorrShifted, GameState.leak, AuthL9.realGS] at hr'
      exfalso; obtain ⟨hsnd_s, hle⟩ := htrans r' hr'
      have hsnd : r'.pos.sender = Party.senderOf tStar :=
        AuthL9.eq_senderOf_of_sendsIn (by rw [← hrt]; exact hsnd_s)
      rw [hrt, hsnd] at hle; omega
  · right; right; rw [hs_eq]; unfold AuthL9.Doomed3
    simp only [afterCorrShifted, GameState.leak, AuthL9.realGS, List.any_cons, Bool.or_eq_true]
    left; simpa [Policy.corrDoom] using hcd

private theorem evalDist_runLDFShiftedPaper_true_eq_zero_of_doomed
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l tStar : ℕ)
    {α : Type} (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (s : GameState (PartyState Γ T Sig SS RS) M (Header T × E))
    (hdoom : DoomedAuthShiftedK4Free l tStar s) :
    𝒟[runLDFShiftedPaper cka prng fs lam qep l tStar oa s] {true} = 0 := by
  apply AuthL9.evalDist_true_eq_zero_of_support
  rintro ⟨a, s'⟩ hmem
  exact doomedAuthShiftedK4Free_not_win (2 + 1) l tStar s'
    (doomedAuthShiftedK4Free_simulateQ_DF (scheme cka prng fs lam) l qep tStar oa hdoom hmem)

/-! ### Shared Generic Step Engine (used by both `Δ = 2 + 1` and `Δ = 2`) -/

/-- Generic `inject` base impl parameterized by `triv`. Matches `injectImpl` and `injectImplB1` by `rfl`. -/
@[expose] def injectImplGen {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (cfg : Config Msg)
    (triv : GameState St Msg C → Pos → Bool) :
    QueryImpl ((Party × C) →ₒ Option (RecvResult Msg)) (StateT (GameState St Msg C) ProbComp) :=
  fun ⟨P, c⟩ => do
    let s ← get
    if s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) then return none
    match sm.receive (s.st P) c with
    | none => return some .rejected
    | some (st', t', i', m') =>
      if qep + 1 < t' then return some .rejected
      let pos : Pos := ⟨P.other, t', i'⟩
      if triv s pos then
        set (s.accept P st' pos)
        return some (.accepted t' i' (some m'))
      else
        if cfg.injectFull t' then set { s with win := true }
        return some .rejected

/-- Generic `inject` engine impl parameterized by `triv`. Matches `injectE` and `injectEB1` by `rfl`. -/
@[expose] def injectEGen {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (Δ qep : ℕ) (cfg : Config M)
    (triv : GameState (VP Γv T Sv SSv RSv) M (Header T × E) → Pos → Bool) :
    QueryImpl ((Party × (Header T × E)) →ₒ Option (RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  fun ⟨P, c⟩ => do
    let es ← get; let s := es.g
    if es.abort || s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) then return none
    match ← liftH (vRecv hk s P (s.st P) c none) with
    | none => abortE; return none
    | some none => return some .rejected
    | some (some (st', t', i', m')) =>
      if qep + 1 < t' then return some .rejected
      let pos : Pos := ⟨P.other, t', i'⟩
      if triv s pos then
        match ← commitE hk s P (s.st P) st' pos with
        | none => return none
        | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
      else
        if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
        return some .rejected

/-- Generic `deliverForge` base impl parameterized by `triv`. Matches `deliverForgeBaseImpl` and `deliverForgeBaseImplB1` by `rfl`. -/
@[expose] def deliverForgeBaseImplGen {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMScheme Key St Msg Coins C) (qep : ℕ) (sameHdr : C → C → Bool) (cfg : Config Msg)
    (triv : GameState St Msg C → Pos → Bool) :
    QueryImpl ((Party × C × C) →ₒ Option (RecvResult Msg)) (StateT (GameState St Msg C) ProbComp) :=
  fun ⟨P, c, c'⟩ => do
    let s ← get
    if s.win then return none
    match s.inTransit P.other c with
    | none => return none
    | some r =>
      if (s.inTransit P.other c').isSome || s.comp.contains r.pos || !(sameHdr c c') then return none
      match sm.receive (s.st P) c' with
      | none => return some .rejected
      | some (st', t', i', m') =>
        if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
        let pos : Pos := ⟨P.other, t', i'⟩
        if triv s pos then
          set (s.accept P st' pos)
          return some (.accepted t' i' (some m'))
        else
          if cfg.injectFull t' then set { s with win := true }
          return some .rejected

/-- Generic `deliverForge` engine impl parameterized by `triv`. Matches `deliverForgeE` and `deliverForgeEB1` by `rfl`. -/
@[expose] def deliverForgeEGen {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (qep : ℕ) (cfg : Config M)
    (triv : GameState (VP Γv T Sv SSv RSv) M (Header T × E) → Pos → Bool) :
    QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  fun ⟨P, c, c'⟩ => do
    let es ← get; let s := es.g
    if es.abort || s.win then return none
    match s.inTransit P.other c with
    | none => return none
    | some r =>
      if (s.inTransit P.other c').isSome || s.comp.contains r.pos || c.1 != c'.1 then return none
      match ← liftH (vRecv hk s P (s.st P) c' none) with
      | none => abortE; return none
      | some none => return some .rejected
      | some (some (st', t', i', m')) =>
        if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
        let pos : Pos := ⟨P.other, t', i'⟩
        if triv s pos then
          match ← commitE hk s P (s.st P) st' pos with
          | none => return none
          | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
        else
          if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
          return some .rejected

@[expose] def fullImplBaseDFShiftedGen
    (sm : SMScheme (KR × KC) (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
    (Δ l qep tStar : ℕ) (trivL : GameState (PartyState Γ T Sig SS RS) M (Header T × E) → Pos → Bool) :
    QueryImpl (ASpecDF) (StateT (GameState (PartyState Γ T Sig SS RS) M (Header T × E)) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState (PartyState Γ T Sig SS RS) M (Header T × E)) ProbComp) +
    ((transmitImpl sm Δ qep + challImpl sm Δ qep (Config.auth tStar) +
      deliverImpl sm (Config.auth tStar) + injectImplGen sm Δ qep (Config.auth tStar) trivL +
      corrImplShiftedPaper (St := PartyState Γ T Sig SS RS) (Msg := M) (C := Header T × E) l) +
      deliverForgeBaseImplGen sm qep sameHdrScheme (Config.auth tStar) trivL)

@[expose] def implEDFShiftedGen
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δ l qep tStar tStarHk : ℕ)
    (trivR : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) → Pos → Bool) :
    QueryImpl (ASpecDF)
      (StateT (EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I))
        (OracleComp (unifSpec + CKA.spec Γ CCoins T I))) :=
  let hk := hooksCKAShifted cka prng fs l tStarHk
  let cfg : Config M := Config.auth tStar
  let π : Policy := ⟨true, some (l - 1), tStar⟩
  let i₀ : QueryImpl unifSpec
      (EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAStateShifted Γ T I)) := coinsE
  HAdd.hAdd i₀
    (HAdd.hAdd
      (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (transmitE hk Δ qep π) (challE hk Δ qep cfg π))
        (deliverE hk fs.maxSkip cfg)) (injectEGen hk Δ qep cfg trivR)) (corrEShiftedPaper l hk π))
      (deliverForgeEGen hk qep cfg trivR))

theorem fullImplBaseDFShiftedPaper_eq_gen
    (sm : SMScheme (KR × KC) (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
    (Δ l qep tStar : ℕ) :
    fullImplBaseDFShiftedPaper sm Δ l qep sameHdrScheme (Config.auth tStar) =
      fullImplBaseDFShiftedGen sm Δ l qep tStar (fun s => s.trivial Δ) := by
  funext t; rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩) <;> rfl

theorem fullImplBaseDFShiftedDir2Paper_eq_gen
    (sm : SMScheme (KR × KC) (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
    (l qep tStar : ℕ) :
    fullImplBaseDFShiftedDir2Paper sm l qep tStar sameHdrScheme (Config.auth tStar) =
      fullImplBaseDFShiftedGen sm 2 l qep tStar (trivB1 tStar) := by
  funext t; rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩) <;> rfl

theorem implEDFShiftedPaper_eq_gen (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δ l qep tStar tStarHk : ℕ) :
    implEDFShiftedPaper l (hooksCKAShifted cka prng fs l tStarHk) Δ qep fs.maxSkip (Config.auth tStar) ⟨true, some (l - 1), tStar⟩ =
      implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk (fun s => s.trivial Δ) := by
  funext t; rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩) <;> rfl

theorem implEDFShiftedDir2Paper_eq_gen (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (l qep tStar tStarHk : ℕ) :
    implEDFShiftedDir2Paper l (hooksCKAShifted cka prng fs l tStarHk) qep fs.maxSkip tStar (Config.auth tStar) ⟨true, some (l - 1), tStar⟩ =
      implEDFShiftedGen cka prng fs 2 l qep tStar tStarHk (trivB1 tStar) := by
  funext t; rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩) <;> rfl

private theorem step_inject_shiftedGen {α : Type}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (Δ l qep tStar tStarHk tStarSync : ℕ)
    (trivL : GameState (PartyState Γ T Sig SS RS) M (Header T × E) → Pos → Bool)
    (trivR : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) → Pos → Bool)
    (outL : GameState (PartyState Γ T Sig SS RS) M (Header T × E) → Bool)
    (outR : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I) → Bool)
    (Sync : GameState (PartyState Γ T Sig SS RS) M (Header T × E) →
      EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I) →
      CKA.GameState Γ T → Prop)
    (hToBase : ∀ {s es sc}, Sync s es sc → Sync9Shifted cka l tStarSync s es sc)
    (hTrivEq : ∀ {s es sc}, Sync s es sc → ∀ (pos : Pos), trivL s pos = trivR es.g pos)
    (hTrivNew : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (i' : ℕ),
      es.g.safeInj Δ = true → trivR es.g ⟨P.other, es.g.epoch P + 1, i'⟩ = false)
    (hWin : ∀ {s es sc}, Sync s es sc →
      Sync { s with win := true } { es with g := { es.g with win := true } } sc)
    (hAccSame : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (vR' : ℕ → Option RS) (pos : Pos),
      pos.epoch ≤ es.g.epoch P →
      Sync (s.accept P { s.st P with vR := vR' } pos)
        { es with g := es.g.accept P { es.g.st P with vR := vR' } pos } sc)
    (hInjDishonest : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (c : Header T × E) (Tn : T)
      (k : Option (RecvResult M) → AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α),
      es.g.win = false → es.g.safeInj Δ = true →
      P.sendsIn c.1.1 = false → c.1.1 = es.g.epoch P + 1 → c.1.2 = some Tn →
      (∀ Tc Ik, es.h.base.cache c.1.1 = some (Tc, Ik) → Tc ≠ Tn) →
      (∀ i', trivR es.g ⟨P.other, c.1.1, i'⟩ = false) →
      (∀ u {s' es' sc'}, Sync s' es' sc' →
        𝒟[runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL (k u) s'] {true} ≤
          𝒟[runRDFShiftedGen cka l (implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk trivR) outR (k u) es' sc'] {true}) →
      𝒟[((match receive cka prng fs (s.st P) c with
          | none => pure (some .rejected, s)
          | some (st', t', i', m') =>
            if qep + 1 < t' then pure (some .rejected, s)
            else if trivL s ⟨P.other, t', i'⟩ then pure (some (.accepted t' i' (some m')), s.accept P st' ⟨P.other, t', i'⟩)
            else if (t' == tStar) then pure (some .rejected, { s with win := true })
            else pure (some .rejected, s)) : ProbComp _) >>= fun res =>
          runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL (k res.1) res.2] {true} ≤
      𝒟[(((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
              CKA.oracleImpl cka 1 (l + 1))
            ((show EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAStateShifted Γ T I) (Option (RecvResult M)) from do
              match ← liftH (vRecv (hooksCKAShifted cka prng fs l tStarHk) es.g P (es.g.st P) c none) with
              | none => abortE; return none
              | some none => return some .rejected
              | some (some (st', t', i', m')) =>
                if qep + 1 < t' then return some .rejected
                else if trivR es.g ⟨P.other, t', i'⟩ then
                  match ← commitE (hooksCKAShifted cka prng fs l tStarHk) es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ with
                  | none => return none
                  | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
                else if (t' == tStar) then do modify fun es => { es with g := { es.g with win := true } }; return some .rejected
                else return some .rejected).run es)).run sc) >>= fun res =>
          runRDFShiftedGen cka l (implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk trivR) outR (k res.1.1) res.1.2 res.2)] {true})
    (P : Party) (c : Header T × E)
    (k : Option (RecvResult M) → AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I)}
    {sc : CKA.GameState Γ T}
    (hs : Sync s es sc)
    (ih : ∀ u {s' es' sc'}, Sync s' es' sc' →
      𝒟[runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL (k u) s'] {true} ≤
        𝒟[runRDFShiftedGen cka l (implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk trivR) outR (k u) es' sc'] {true}) :
    𝒟[((injectImplGen (scheme cka prng fs lam) Δ qep (Config.auth tStar) trivL (P, c)).run s) >>= fun res =>
        runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL (k res.1) res.2] {true} ≤
      𝒟[(((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
            CKA.oracleImpl cka 1 (l + 1))
          ((injectEGen (hooksCKAShifted cka prng fs l tStarHk) Δ qep (Config.auth tStar) trivR (P, c)).run es)).run sc) >>= fun res =>
        runRDFShiftedGen cka l (implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk trivR) outR (k res.1.1) res.1.2 res.2)] {true} := by
  have hsm_rcv : (scheme cka prng fs lam).receive = receive cka prng fs := rfl
  have hsb := hToBase hs
  have habort : es.abort = false := hsb.baseSync.no_abort
  have hwin : s.win = es.g.win := by rw [hsb.baseSync.s_eq]; rfl
  have hin_eq : s.inTransit P.other c = es.g.inTransit P.other c := by rw [hsb.baseSync.s_eq]; rfl
  have hsafe_eq : s.safeInj Δ = es.g.safeInj Δ := by rw [hsb.baseSync.s_eq]; rfl
  dsimp only [injectImplGen, injectEGen, Config.auth]
  simp only [habort, Bool.false_or, hwin, hin_eq, hsafe_eq, StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hcond : (es.g.win || (es.g.inTransit P.other c).isSome || !es.g.safeInj Δ) = true
  · simp [hcond, ih none hs]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hw_f : es.g.win = false := by cases h : es.g.win <;> simp [h] at hcond ⊢
    have hsafe : es.g.safeInj Δ = true := by cases h : es.g.safeInj Δ <;> simp [h] at hcond ⊢
    by_cases hguard : (P.sendsIn c.1.1 || decide (es.g.epoch P + 1 < c.1.1)) = true
    · obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_guard_true cka prng fs 1 (some (l - 1)) tStarHk
        (rec := none) hsb.baseSync hguard
      dsimp only at hrcvL hrcvR
      rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]
      simp [ih (some .rejected) hs]
    · have hnsend : P.sendsIn c.1.1 = false := by cases h : P.sendsIn c.1.1 <;> simp [h] at hguard ⊢
      have hle_P1 : c.1.1 ≤ es.g.epoch P + 1 := by simp [hnsend] at hguard; omega
      by_cases hstep : c.1.1 = es.g.epoch P + 1
      · have htriv_f : ∀ i', trivR es.g ⟨P.other, c.1.1, i'⟩ = false := fun i' => by
          rw [hstep]; exact hTrivNew hs P i' hsafe
        cases hc2 : c.1.2 with
        | none =>
          obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_new_none cka prng fs 1 (some (l - 1)) tStarHk
            (rec := none) hsb.baseSync hnsend hstep hc2
          dsimp only at hrcvL hrcvR
          rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]
          simp [ih (some .rejected) hs]
        | some Tn =>
          by_cases hhon_ex : ∃ I_t, es.h.base.cache c.1.1 = some (Tn, I_t)
          · rcases hhon_ex with ⟨I_t, hcache'⟩
            have hle_max : c.1.1 ≤ max (es.g.epoch .A) (es.g.epoch .B) := by
              by_contra hgt; have hnone := hsb.baseSync.cache_gt c.1.1 (by dsimp; omega)
              dsimp only at hnone; rw [hnone] at hcache'; nomatch hcache'
            have heq_other : es.g.epoch P + 1 = es.g.epoch P.other := by
              have hle2 := hsb.baseSync.epoch_le P.other; dsimp only at hle2; rw [Party.other_other] at hle2
              cases P <;> simp [Party.other] at hle_max hstep hle2 ⊢ <;> omega
            obtain ⟨T_t, I_t', hcache_step, _, _, hI, _⟩ := hsb.baseSync.cka_step P heq_other
            dsimp only at hcache_step hI; rw [← heq_other, ← hstep, hcache'] at hcache_step
            injection hcache_step with hpair; injection hpair with hT_eq hI_eq; subst hT_eq hI_eq
            obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_new_honest cka prng fs 1 (some (l - 1)) tStarHk
              (rec := none) hsb.baseSync hnsend hstep hc2 hcache' hI
            dsimp only at hrcvL hrcvR
            rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
            cases hfs : fs.receive (fs.initReceiver (prng.up (es.g.st P).root I_t).2) c.1 c.2 with
            | none => simp [ih (some .rejected) hs]
            | some val =>
              rcases val with ⟨v', i', m'⟩
              simp only [hTrivEq hs, htriv_f, Bool.false_eq_true, ↓reduceIte]
              by_cases hqep : qep + 1 < c.1.1
              · simp [hqep, ih (some .rejected) hs]
              · simp only [hqep, ↓reduceIte]
                by_cases hfull : (c.1.1 == tStar) = true
                · simp only [hfull, ↓reduceIte, StateT.run_bind, StateT.run_set,
                    StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure]
                  exact ih (some .rejected) (hWin hs)
                · simp [hfull, ih (some .rejected) hs]
          · have hhon : ∀ Tc Ik, es.h.base.cache c.1.1 = some (Tc, Ik) → Tc ≠ Tn := fun Tc Ik hc heq =>
              hhon_ex ⟨Ik, heq ▸ hc⟩
            refine (le_of_eq (congrArg (fun (m : ProbComp (Option (RecvResult M) × GameState (PartyState Γ T Sig SS RS) M (Header T × E))) => 𝒟[m >>= fun res =>
              runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL (k res.1) res.2] {true}) ?_)).trans
              ((hInjDishonest hs P c Tn k hw_f hsafe hnsend hstep hc2 hhon htriv_f @ih).trans
                (le_of_eq (congrArg (fun (m : EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAStateShifted Γ T I) (Option (RecvResult M))) =>
                  𝒟[(((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
                      CKA.oracleImpl cka 1 (l + 1)) (m.run es)).run sc) >>= fun res =>
                    runRDFShiftedGen cka l (implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk trivR) outR (k res.1.1) res.1.2 res.2)] {true}) ?_)))
            · rw [hsm_rcv]; cases receive cka prng fs (s.st P) c with
              | none => rfl
              | some val =>
                rcases val with ⟨st', t', i', m'⟩; dsimp only
                split_ifs <;> simp [StateT.run_set, StateT.run_pure]
            · refine congrArg (Bind.bind (liftH (vRecv (hooksCKAShifted cka prng fs l tStarHk) es.g P (es.g.st P) c none))) ?_
              funext res
              cases res with
              | none => rfl
              | some opt =>
                cases opt with
                | none => rfl
                | some val =>
                  rcases val with ⟨st', t', i', m'⟩; dsimp only
                  split_ifs <;> first | rfl | (refine congrArg (Bind.bind _) ?_; funext o; cases o <;> rfl)
      · have hle_P : c.1.1 ≤ es.g.epoch P := by omega
        obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_same_epoch cka prng fs 1 (some (l - 1)) tStarHk
          (rec := none) hsb.baseSync hnsend hle_P
        dsimp only at hrcvL hrcvR
        rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
        cases hv : (es.g.st P).vR c.1.1 with
        | none => simp [ih (some .rejected) hs]
        | some v =>
          simp only []
          cases hfs : fs.receive v c.1 c.2 with
          | none => simp [ih (some .rejected) hs]
          | some val =>
            rcases val with ⟨v', i', m'⟩; simp only []
            by_cases hqep : qep + 1 < c.1.1
            · simp [hqep, ih (some .rejected) hs]
            · simp only [hqep, ↓reduceIte, hTrivEq hs]
              by_cases htriv : trivR es.g ⟨P.other, c.1.1, i'⟩ = true
              · have hcom := commitE_same_shifted cka prng fs l tStarHk (P := P)
                  (new := { es.g.st P with vR := Function.update (es.g.st P).vR c.1.1 (some v') })
                  (pos := ⟨P.other, c.1.1, i'⟩) (es := es) (sc := sc) rfl
                have hsync := hAccSame hs P (Function.update (es.g.st P).vR c.1.1 (some v'))
                  ⟨P.other, c.1.1, i'⟩ hle_P
                simp only [htriv, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind,
                  StateT.run_pure, simulateQ_bind, hcom, StateT.run_modify, simulateQ_pure]
                exact ih _ hsync
              · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
                by_cases hfull : (c.1.1 == tStar) = true
                · simp only [hfull, ↓reduceIte, StateT.run_bind, StateT.run_set,
                    StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure]
                  exact ih (some .rejected) (hWin hs)
                · simp [hfull, ih (some .rejected) hs]

private theorem step_deliverForge_shiftedGen {α : Type}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (Δ l qep tStar tStarHk tStarSync : ℕ)
    (trivL : GameState (PartyState Γ T Sig SS RS) M (Header T × E) → Pos → Bool)
    (trivR : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) → Pos → Bool)
    (outL : GameState (PartyState Γ T Sig SS RS) M (Header T × E) → Bool)
    (outR : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I) → Bool)
    (Sync : GameState (PartyState Γ T Sig SS RS) M (Header T × E) →
      EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I) →
      CKA.GameState Γ T → Prop)
    (hToBase : ∀ {s es sc}, Sync s es sc → Sync9Shifted cka l tStarSync s es sc)
    (hTrivEq : ∀ {s es sc}, Sync s es sc → ∀ (pos : Pos), trivL s pos = trivR es.g pos)
    (hWin : ∀ {s es sc}, Sync s es sc →
      Sync { s with win := true } { es with g := { es.g with win := true } } sc)
    (hAccSame : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (vR' : ℕ → Option RS) (pos : Pos),
      pos.epoch ≤ es.g.epoch P →
      Sync (s.accept P { s.st P with vR := vR' } pos)
        { es with g := es.g.accept P { es.g.st P with vR := vR' } pos } sc)
    (hAccNew : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (σ' : Sig) (vR' : ℕ → Option RS)
      (pos : Pos), pos.epoch = es.g.epoch P + 1 → es.g.epoch P + 1 = es.g.epoch P.other →
      P.sendsIn pos.epoch = false → ∀ (T_t : T),
      (∀ rs, cka.AgreesFrom (cka.receive (s.st P).γ T_t).1 (s.st P.other).γ rs) →
      let γ_r' := (cka.receive (s.st P).γ T_t).1
      let γ_v' : Option Γ := if AuthL9.isLocal (some (l - 1)) 1 pos.epoch then some γ_r' else none
      let h' : CKAStateShifted Γ T I :=
        if pos.epoch + 1 ≤ l then { es.h with γPre := Function.update es.h.γPre P (some γ_r') } else es.h
      let sc' : CKA.GameState Γ T :=
        if AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) then sc else sc.afterReceive P γ_r'
      Sync (s.accept P { s.st P with tcur := pos.epoch, γ := γ_r', root := σ', vR := vR' } pos)
        { es with g := es.g.accept P { es.g.st P with tcur := pos.epoch, γ := γ_v', root := σ', vR := vR' } pos, h := h' } sc')
    (P : Party) (c c' : Header T × E)
    (k : Option (RecvResult M) → AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I)}
    {sc : CKA.GameState Γ T}
    (hs : Sync s es sc)
    (ih : ∀ u {s' es' sc'}, Sync s' es' sc' →
      𝒟[runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL (k u) s'] {true} ≤
        𝒟[runRDFShiftedGen cka l (implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk trivR) outR (k u) es' sc'] {true}) :
    𝒟[((deliverForgeBaseImplGen (scheme cka prng fs lam) qep sameHdrScheme (Config.auth tStar) trivL (P, c, c')).run s) >>= fun res =>
        runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL (k res.1) res.2] {true} ≤
      𝒟[(((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
            CKA.oracleImpl cka 1 (l + 1))
          ((deliverForgeEGen (hooksCKAShifted cka prng fs l tStarHk) qep (Config.auth tStar) trivR (P, c, c')).run es)).run sc) >>= fun res =>
        runRDFShiftedGen cka l (implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk trivR) outR (k res.1.1) res.1.2 res.2)] {true} := by
  have hsm_rcv : (scheme cka prng fs lam).receive = receive cka prng fs := rfl
  have hsb := hToBase hs
  have habort : es.abort = false := hsb.baseSync.no_abort
  have hwin : s.win = es.g.win := by rw [hsb.baseSync.s_eq]; rfl
  have hin_eq : s.inTransit P.other c = es.g.inTransit P.other c := by rw [hsb.baseSync.s_eq]; rfl
  have hin'_eq : s.inTransit P.other c' = es.g.inTransit P.other c' := by rw [hsb.baseSync.s_eq]; rfl
  have hcomp_eq : ∀ pos, s.comp.contains pos = es.g.comp.contains pos := fun pos => by rw [hsb.baseSync.s_eq]; rfl
  have hbne : (!(c.1 == c'.1)) = (c.1 != c'.1) := rfl
  have hcommitE_eq : commitE (hooksCKAShifted cka prng fs l tStarHk) = commitE (hooksCKAShifted cka prng fs l tStarSync) := rfl
  dsimp only [deliverForgeBaseImplGen, deliverForgeEGen, sameHdrScheme, Config.auth]
  simp only [habort, Bool.false_or, hwin, hin_eq, hin'_eq, hcomp_eq, hbne,
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hw : es.g.win = true
  · simp [hw, ih none hs]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases hin : es.g.inTransit P.other c with
    | none => simp [ih none hs]
    | some r =>
      simp only []
      by_cases hguard : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || (c.1 != c'.1)) = true
      · simp only [hguard, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]; exact ih none hs
      · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
        have hhdr : c'.1 = c.1 := by
          rcases Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hguard) with ⟨_, h2⟩
          exact (bne_eq_false_iff_eq.mp h2).symm
        obtain ⟨hmem, hsnd, hct⟩ := AuthL9.mem_trans_of_inTransit hin
        obtain ⟨ht_ep, hsnd_sends, hle_snd, hTcur⟩ := hsb.baseSync.trans_inv r hmem
        dsimp only at ht_ep hsnd_sends hle_snd hTcur
        have hpos_c : r.pos.epoch = c'.1.1 := by rw [hhdr, ← hct, ht_ep]
        have hnsend : P.sendsIn c'.1.1 = false := by
          have h1 : P.other.sendsIn c'.1.1 = true := by rw [← hpos_c, ← hsnd]; exact hsnd_sends
          rw [AuthL9.sendsIn_other, Bool.not_eq_true'] at h1; exact h1
        have hle_other : c'.1.1 ≤ es.g.epoch P.other := by rw [← hpos_c, ← hsnd]; exact hle_snd
        have hle_P1 : c'.1.1 ≤ es.g.epoch P + 1 := by
          have hle2 := hsb.baseSync.epoch_le P.other; dsimp only at hle2; rw [Party.other_other] at hle2; omega
        have hne_ep : (c'.1.1 != r.pos.epoch) = false := by rw [bne_eq_false_iff_eq, hpos_c]
        by_cases hstep : c'.1.1 = es.g.epoch P + 1
        · have heq_other : es.g.epoch P + 1 = es.g.epoch P.other :=
            hsb.baseSync.epoch_eq_of_deliver_step hmem hsnd (by rw [hct, ← hhdr]; exact hstep)
          obtain ⟨T_t, I_t, hcache, hT_other, hl_msg, hI, hagr⟩ := hsb.baseSync.cka_step P heq_other
          dsimp only at hcache hT_other hl_msg hI hagr
          have hcT : c'.1.2 = some T_t := by rw [hhdr, ← hct, hTcur (by rw [hsnd]; omega), hsnd, hT_other]
          have hcache' : es.h.base.cache c'.1.1 = some (T_t, I_t) := by rwa [hstep, heq_other]
          obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_new_honest cka prng fs 1 (some (l - 1)) tStarHk
            (rec := none) hsb.baseSync hnsend hstep hcT hcache' hI
          dsimp only at hrcvL hrcvR
          rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
          cases hfs : fs.receive (fs.initReceiver (prng.up (es.g.st P).root I_t).2) c'.1 c'.2 with
          | none => simp [ih (some .rejected) hs]
          | some val =>
            rcases val with ⟨v', i', m'⟩; simp only [hne_ep, Bool.or_false]
            by_cases hqep : decide (qep + 1 < c'.1.1) = true
            · simp [hqep, ih (some .rejected) hs]
            · simp only [hqep, Bool.false_eq_true, ↓reduceIte, hTrivEq hs]
              by_cases htriv : trivR es.g ⟨P.other, c'.1.1, i'⟩ = true
              · rw [hcommitE_eq]
                have hcom := commitE_new_shifted cka prng fs (pos := ⟨P.other, c'.1.1, i'⟩)
                  (prng.up (es.g.st P).root I_t).1 (Function.update (es.g.st P).vR c'.1.1 (some v'))
                  hsb hstep heq_other T_t (hl_msg (l - 1) rfl)
                have hsync := hAccNew hs P (prng.up (es.g.st P).root I_t).1
                  (Function.update (es.g.st P).vR c'.1.1 (some v')) ⟨P.other, c'.1.1, i'⟩
                  hstep heq_other hnsend T_t hagr
                dsimp only at hcom hsync
                simp only [htriv, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind,
                  StateT.run_pure, simulateQ_bind, hcom, StateT.run_modify, simulateQ_pure]
                exact ih _ hsync
              · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
                by_cases hfull : (c'.1.1 == tStar) = true
                · simp only [hfull, ↓reduceIte, StateT.run_bind, StateT.run_set,
                    StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure]
                  exact ih (some .rejected) (hWin hs)
                · simp [hfull, ih (some .rejected) hs]
        · have hle_P : c'.1.1 ≤ es.g.epoch P := by omega
          obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_same_epoch cka prng fs 1 (some (l - 1)) tStarHk
            (rec := none) hsb.baseSync hnsend hle_P
          dsimp only at hrcvL hrcvR
          rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
          cases hv : (es.g.st P).vR c'.1.1 with
          | none => simp [ih (some .rejected) hs]
          | some v =>
            simp only []
            cases hfs : fs.receive v c'.1 c'.2 with
            | none => simp [ih (some .rejected) hs]
            | some val =>
              rcases val with ⟨v', i', m'⟩; simp only [hne_ep, Bool.or_false]
              by_cases hqep : decide (qep + 1 < c'.1.1) = true
              · simp [hqep, ih (some .rejected) hs]
              · simp only [hqep, Bool.false_eq_true, ↓reduceIte, hTrivEq hs]
                by_cases htriv : trivR es.g ⟨P.other, c'.1.1, i'⟩ = true
                · have hcom := commitE_same_shifted cka prng fs l tStarHk (P := P)
                    (new := { es.g.st P with vR := Function.update (es.g.st P).vR c'.1.1 (some v') })
                    (pos := ⟨P.other, c'.1.1, i'⟩) (es := es) (sc := sc) rfl
                  have hsync := hAccSame hs P (Function.update (es.g.st P).vR c'.1.1 (some v'))
                    ⟨P.other, c'.1.1, i'⟩ hle_P
                  simp only [htriv, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind,
                    StateT.run_pure, simulateQ_bind, hcom, StateT.run_modify, simulateQ_pure]
                  exact ih _ hsync
                · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
                  by_cases hfull : (c'.1.1 == tStar) = true
                  · simp only [hfull, ↓reduceIte, StateT.run_bind, StateT.run_set,
                      StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure]
                    exact ih (some .rejected) (hWin hs)
                  · simp [hfull, ih (some .rejected) hs]

theorem runLDFShiftedGen_le_runRDFShiftedGen {α : Type}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (Δ l qep tStar tStarHk tStarSync : ℕ)
    (trivL : GameState (PartyState Γ T Sig SS RS) M (Header T × E) → Pos → Bool)
    (trivR : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) → Pos → Bool)
    (outL : GameState (PartyState Γ T Sig SS RS) M (Header T × E) → Bool)
    (outR : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I) → Bool)
    (Sync : GameState (PartyState Γ T Sig SS RS) M (Header T × E) →
      EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I) →
      CKA.GameState Γ T → Prop)
    (hToBase : ∀ {s es sc}, Sync s es sc → Sync9Shifted cka l tStarSync s es sc)
    (hPure : ∀ {s es sc}, Sync s es sc → outL s = true → outR es = true)
    (hTrivEq : ∀ {s es sc}, Sync s es sc → ∀ (pos : Pos), trivL s pos = trivR es.g pos)
    (hTrivNew : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (i' : ℕ),
      es.g.safeInj Δ = true → trivR es.g ⟨P.other, es.g.epoch P + 1, i'⟩ = false)
    (hWin : ∀ {s es sc}, Sync s es sc →
      Sync { s with win := true } { es with g := { es.g with win := true } } sc)
    (hAccSame : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (vR' : ℕ → Option RS) (pos : Pos),
      pos.epoch ≤ es.g.epoch P →
      Sync (s.accept P { s.st P with vR := vR' } pos)
        { es with g := es.g.accept P { es.g.st P with vR := vR' } pos } sc)
    (hAccNew : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (σ' : Sig) (vR' : ℕ → Option RS)
      (pos : Pos), pos.epoch = es.g.epoch P + 1 → es.g.epoch P + 1 = es.g.epoch P.other →
      P.sendsIn pos.epoch = false → ∀ (T_t : T),
      (∀ rs, cka.AgreesFrom (cka.receive (s.st P).γ T_t).1 (s.st P.other).γ rs) →
      let γ_r' := (cka.receive (s.st P).γ T_t).1
      let γ_v' : Option Γ := if AuthL9.isLocal (some (l - 1)) 1 pos.epoch then some γ_r' else none
      let h' : CKAStateShifted Γ T I :=
        if pos.epoch + 1 ≤ l then { es.h with γPre := Function.update es.h.γPre P (some γ_r') } else es.h
      let sc' : CKA.GameState Γ T :=
        if AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) then sc else sc.afterReceive P γ_r'
      Sync (s.accept P { s.st P with tcur := pos.epoch, γ := γ_r', root := σ', vR := vR' } pos)
        { es with g := es.g.accept P { es.g.st P with tcur := pos.epoch, γ := γ_v', root := σ', vR := vR' } pos, h := h' } sc')
    (hTrRun : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (m : M), es.g.win = false →
      ((transmitImpl (scheme cka prng fs lam) Δ qep (P, m, none)).run s) =
        ($ᵗ CCoins >>= fun coins =>
          match es.g.epMgmt Δ qep P false with
          | none => pure (none, s)
          | some s₁ =>
            let out := send cka prng fs (s.st P) m coins
            pure (some out.2,
              (AuthL9.realGS sc s₁).record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false)))
    (hDoomLeak : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (m : M) (coins : CCoins) (s₁),
      es.g.win = false → es.g.epMgmt Δ qep P false = some s₁ →
      (Policy.mk true (some (l - 1)) tStar).leakDoom es.g s₁ = true →
      ∀ (oa' : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α),
        let out := send cka prng fs (s.st P) m coins
        𝒟[runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL oa'
          ((AuthL9.realGS sc s₁).record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false)] {true} = 0)
    (hSendSame : ∀ {s es sc}, Sync s es sc → ∀ (P : Party),
      P.sendsIn (es.g.epoch P + 1) = false → ∀ (vS' : Option SS) (m : M) (e : E),
      let rec_P : Record M (Header T × E) := ⟨⟨P, es.g.epoch P, es.g.idx P + 1⟩, m, ((es.g.epoch P, (es.g.st P).curCkaMsg), e)⟩
      Sync (s.record Δ P { s.st P with vS := vS' } rec_P false)
        { es with g := es.g.record Δ P { es.g.st P with vS := vS' } rec_P false } sc)
    (hSendNew : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (s₁),
      P.sendsIn (es.g.epoch P + 1) = true → es.g.epMgmt Δ qep P false = some s₁ →
      ∀ (coins : CCoins) (m : M),
      let t := es.g.epoch P + 1
      let c_cka := cka.send (s.st P).γ coins
      let p := prng.up (es.g.st P).root c_cka.2.2
      let out_fs := fs.send (fs.initSender p.2) (t, some c_cka.2.1) m
      let γv' : Option Γ := if AuthL9.isLocal (some (l - 1)) 1 t then some c_cka.1 else none
      let rec_P : Record M (Header T × E) := ⟨⟨P, t, 1⟩, m, ((t, some c_cka.2.1), out_fs.2)⟩
      let h' : CKAStateShifted Γ T I :=
        { base := { cache := Function.update es.h.base.cache t (some (c_cka.2.1, c_cka.2.2)) }
          γPre := if t + 1 ≤ l then Function.update es.h.γPre P (some c_cka.1) else es.h.γPre }
      let sc' : CKA.GameState Γ T :=
        if AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) then sc else sc.afterSend P c_cka.1 c_cka.2.1
      Sync ((AuthL9.realGS sc s₁).record Δ P { s.st P with tcur := t, γ := c_cka.1, curCkaMsg := some c_cka.2.1, root := p.1, vS := some out_fs.1 } rec_P false)
        { es with g := s₁.record Δ P { es.g.st P with tcur := t, γ := γv', curCkaMsg := some c_cka.2.1, root := p.1, vS := some out_fs.1 } rec_P false, h := h' } sc')
    (hCorrSync : ∀ {s es sc}, Sync s es sc → ∀ P : Party,
      Sync (afterCorrShifted l s P) { es with g := afterCorrShifted l es.g P } sc)
    (hDoomCorr : ∀ {s es sc}, Sync s es sc → ∀ (P : Party), es.g.win = false →
      ((Policy.mk true (some (l - 1)) tStar).leakDoom es.g (afterCorrShifted l es.g P) ||
        (Policy.mk true (some (l - 1)) tStar).corrDoom es.g P) = true →
      ∀ (oa' : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α),
        𝒟[runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL oa'
          (afterCorrShifted l s P)] {true} = 0)
    (hCorrNonLoc : ∀ {s es sc}, Sync s es sc → ∀ (P : Party)
      (oa' : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α),
      es.g.win = false →
      (Policy.mk true (some (l - 1)) tStar).leakDoom es.g (afterCorrShifted l es.g P) = false →
      (Policy.mk true (some (l - 1)) tStar).corrDoom es.g P = false →
      AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) = false →
      es.g.epoch P + 1 ≤ l ∨
        𝒟[runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL oa'
          (afterCorrShifted l s P)] {true} = 0)
    (hInjDishonest : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (c : Header T × E) (Tn : T)
      (k : Option (RecvResult M) → AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α),
      es.g.win = false → es.g.safeInj Δ = true →
      P.sendsIn c.1.1 = false → c.1.1 = es.g.epoch P + 1 → c.1.2 = some Tn →
      (∀ Tc Ik, es.h.base.cache c.1.1 = some (Tc, Ik) → Tc ≠ Tn) →
      (∀ i', trivR es.g ⟨P.other, c.1.1, i'⟩ = false) →
      (∀ u {s' es' sc'}, Sync s' es' sc' →
        𝒟[runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL (k u) s'] {true} ≤
          𝒟[runRDFShiftedGen cka l (implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk trivR) outR (k u) es' sc'] {true}) →
      𝒟[((match receive cka prng fs (s.st P) c with
          | none => pure (some .rejected, s)
          | some (st', t', i', m') =>
            if qep + 1 < t' then pure (some .rejected, s)
            else if trivL s ⟨P.other, t', i'⟩ then pure (some (.accepted t' i' (some m')), s.accept P st' ⟨P.other, t', i'⟩)
            else if (t' == tStar) then pure (some .rejected, { s with win := true })
            else pure (some .rejected, s)) : ProbComp _) >>= fun res =>
          runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL (k res.1) res.2] {true} ≤
      𝒟[(((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
              CKA.oracleImpl cka 1 (l + 1))
            ((show EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAStateShifted Γ T I) (Option (RecvResult M)) from do
              match ← liftH (vRecv (hooksCKAShifted cka prng fs l tStarHk) es.g P (es.g.st P) c none) with
              | none => abortE; return none
              | some none => return some .rejected
              | some (some (st', t', i', m')) =>
                if qep + 1 < t' then return some .rejected
                else if trivR es.g ⟨P.other, t', i'⟩ then
                  match ← commitE (hooksCKAShifted cka prng fs l tStarHk) es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ with
                  | none => return none
                  | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
                else if (t' == tStar) then do modify fun es => { es with g := { es.g with win := true } }; return some .rejected
                else return some .rejected).run es)).run sc) >>= fun res =>
          runRDFShiftedGen cka l (implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk trivR) outR (k res.1.1) res.1.2 res.2)] {true})
    {oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α}
    (hnbc : AuthL9DFDir2.NoBadCoinsDF oa)
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I)}
    {sc : CKA.GameState Γ T}
    (hs : Sync s es sc) :
    𝒟[runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL) outL oa s] {true} ≤
      𝒟[runRDFShiftedGen cka l (implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk trivR) outR oa es sc] {true} := by
  let implL := fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar trivL
  let implR := implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk trivR
  let runL := fun {β} => runLDFShiftedGen implL outL (α := β)
  let runR := fun {β} => runRDFShiftedGen cka l implR outR (α := β)
  change 𝒟[runL oa s] {true} ≤ 𝒟[runR oa es sc] {true}
  have hvSend_eq : vSend (hooksCKAShifted cka prng fs l tStarHk) = vSend (hooksCKAShifted cka prng fs l tStarSync) := rfl
  have hcommitE_eq : commitE (hooksCKAShifted cka prng fs l tStarHk) = commitE (hooksCKAShifted cka prng fs l tStarSync) := rfl
  induction hnbc generalizing s es sc with
  | pure a =>
    simp only [runL, runR, runLDFShiftedGen, runRDFShiftedGen, simulateQ_pure, StateT.run_pure,
      pure_bind, evalDist_pure, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    cases ho : outL s
    · simp
    · simp [hPure hs ho]
  | query_bind t k hno_bad _ ih =>
    have hqL : runL (query (spec := ASpecDF) t >>= k) s =
        ((implL t).run s >>= fun res => runL (k res.1) res.2) := by
      simp [runL, runLDFShiftedGen, StateT.run_bind]
    have hqR : runR (query (spec := ASpecDF) t >>= k) es sc =
        (((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
            CKA.oracleImpl cka 1 (l + 1)) ((implR t).run es)).run sc) >>=
          fun res => runR (k res.1.1) res.1.2 res.2) := by
      simp [runR, runRDFShiftedGen, StateT.run_bind]
    rw [hqL, hqR]
    have hsb := hToBase hs
    have habort : es.abort = false := hsb.baseSync.no_abort
    have hwin : s.win = es.g.win := by rw [hsb.baseSync.s_eq]; rfl
    rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · -- coins
      dsimp only [implL, implR, fullImplBaseDFShiftedGen, implEDFShiftedGen]
      simp only [QueryImpl.add_apply, coinsE, StateT.run_lift, simulateQ_bind,
        AuthL9.simulateQ_query_eq, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        bind_assoc, pure_bind]
      rw [AuthL9.liftTarget_ofLift_unifSpec_run, AuthL9.liftTarget_ofLift_unifSpec_run]
      simp only [bind_assoc, pure_bind]
      exact OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
        fun u _ => ih u hs
    · -- transmit
      have hr : r = none := hno_bad P m r rfl; subst hr
      dsimp only [implL, implR, fullImplBaseDFShiftedGen, implEDFShiftedGen, QueryImpl.add_apply]
      by_cases hw : es.g.win = true
      · dsimp only [transmitImpl, transmitE]; simp [habort, hw, hwin, ih none hs]
      · have hw_f : es.g.win = false := Bool.eq_false_iff.mpr hw
        rw [hTrRun hs P m hw_f]
        dsimp only [transmitE]
        simp only [habort, hw_f, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_get, pure_bind, bind_assoc, Option.isSome_none]
        cases hep : es.g.epMgmt Δ qep P false with
        | none =>
          simp only [pure_bind, StateT.run_pure, simulateQ_pure, OracleComp.evalDist_bind_const]
          exact ih none hs
        | some s₁ =>
          have hs₁_st : s₁.st = es.g.st := by
            unfold GameState.epMgmt at hep
            split_ifs at hep <;> (injection hep with hep; subst hep; simp [GameState.leak])
          simp only []
          by_cases hld : (Policy.mk true (some (l - 1)) tStar).leakDoom es.g s₁ = true
          · simp only [hld, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify, pure_bind,
              StateT.run_pure, simulateQ_pure]
            have hL0 : 𝒟[$ᵗ CCoins >>= fun coins =>
                runL (k (some (send cka prng fs (s.st P) m coins).2))
                  ((AuthL9.realGS sc s₁).record Δ P (send cka prng fs (s.st P) m coins).1
                    ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, (send cka prng fs (s.st P) m coins).2⟩ false)] {true} ≤
                𝒟[$ᵗ CCoins >>= fun _ => (pure false : ProbComp Bool)] {true} :=
              OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun coins _ => by
                rw [hDoomLeak hs P m coins s₁ hw_f hep hld _]; exact zero_le
            rw [OracleComp.evalDist_bind_const] at hL0
            have h0 : 𝒟[(pure false : ProbComp Bool)] {true} = 0 := by simp
            rw [h0] at hL0; exact hL0.trans zero_le
          · simp only [hld, Bool.false_eq_true, ↓reduceIte, hs₁_st, hvSend_eq]
            by_cases hsend : P.sendsIn (es.g.epoch P + 1) = true
            · have hq : ¬qep < es.g.epoch P + 1 := by intro hq; simp [GameState.epMgmt, hsend, hq] at hep
              have hs₁_ep : s₁.epoch P = es.g.epoch P + 1 := by
                unfold GameState.epMgmt at hep; simp only [hsend, hq, ↓reduceIte] at hep
                split_ifs at hep <;> (injection hep with hep; subst hep; simp [GameState.leak])
              have hs₁_idx : s₁.idx P = 0 := by
                unfold GameState.epMgmt at hep; simp only [hsend, hq, ↓reduceIte] at hep
                split_ifs at hep <;> (injection hep with hep; subst hep; simp [GameState.leak])
              have hsend_eq := fun coins =>
                AuthL9.send_new_eq cka prng fs 1 (some (l - 1)) tStarSync (m := m) (coins := coins)
                  hsb.baseSync hsend
              dsimp only at hsend_eq
              by_cases hloc : AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) = true
              · have hvR := vSend_new_local_shifted cka prng fs (m := m) (r := none) (s₁ := s₁) hsb hsend hloc
                rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hvR]
                simp only [bind_assoc, pure_bind, hs₁_ep, hs₁_idx]
                refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun coins _ => ?_
                rw [hsend_eq coins]; exact ih _ (hSendNew hs P s₁ hsend hep coins m)
              · have hvR := vSend_new_nonlocal_none_shifted cka prng fs (m := m) (s₁ := s₁) hsb hsend (Bool.eq_false_iff.mpr hloc)
                rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hvR]
                simp only [bind_assoc, pure_bind, hs₁_ep, hs₁_idx]
                refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun coins _ => ?_
                rw [hsend_eq coins]; exact ih _ (hSendNew hs P s₁ hsend hep coins m)
            · have hnsend : P.sendsIn (es.g.epoch P + 1) = false := Bool.eq_false_iff.mpr hsend
              have hs₁_eq : s₁ = es.g := by
                unfold GameState.epMgmt at hep; simp only [hnsend, Bool.false_eq_true, ↓reduceIte] at hep
                split_ifs at hep; injection hep with hep; exact hep.symm
              subst hs₁_eq
              obtain ⟨hsendL, hsendR⟩ := vSend_same_epoch_shifted cka prng fs (m := m) (r := none) hsb hnsend
              rw [StateT.run_bind, hsendR]
              simp only [hsendL, hsb.baseSync.s_eq.symm, pure_bind, OracleComp.evalDist_bind_const]
              exact ih _ (hSendSame hs P hnsend _ m _)
    · -- chall
      dsimp only [implL, implR, fullImplBaseDFShiftedGen, implEDFShiftedGen,
        QueryImpl.add_apply, challImpl, challE, Config.auth]
      simp only [habort, Bool.false_or, hwin, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hw : es.g.win = true
      · simp [hw, ih none hs]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
        cases r with
        | none =>
          simp only [samIfNec, Option.isSome, StateT.run_monadLift, monadLift_self,
            StateT.run_bind, bind_assoc, pure_bind]
          cases s.epMgmt Δ qep P false <;> cases es.g.epMgmt Δ qep P false <;>
            simp [OracleComp.evalDist_bind_const, ih none hs]
        | some c =>
          simp only [samIfNec, Option.isSome, StateT.run_monadLift, monadLift_self,
            StateT.run_bind, pure_bind]
          cases s.epMgmt Δ qep P true <;> cases es.g.epMgmt Δ qep P true <;> simp [ih none hs]
    · -- deliver
      dsimp only [implL, implR, fullImplBaseDFShiftedGen, implEDFShiftedGen,
        QueryImpl.add_apply, deliverImpl, deliverE, Config.auth]
      have hin_eq : s.inTransit P.other c = es.g.inTransit P.other c := by rw [hsb.baseSync.s_eq]; rfl
      have hch_eq : s.chall = es.g.chall := by rw [hsb.baseSync.s_eq]; rfl
      simp only [habort, Bool.false_or, hwin, hin_eq, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hw : es.g.win = true
      · simp [hw, ih none hs]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        cases hin : es.g.inTransit P.other c with
        | none => simp [ih none hs]
        | some r =>
          simp only []
          obtain ⟨hmem, hsnd, hct⟩ := AuthL9.mem_trans_of_inTransit hin
          obtain ⟨ht_ep, hsnd_sends, hle_snd, hTcur⟩ := hsb.baseSync.trans_inv r hmem
          dsimp only at ht_ep hsnd_sends hle_snd hTcur
          have hpos_c : r.pos.epoch = c.1.1 := by rw [← hct, ht_ep]
          have hnsend : P.sendsIn c.1.1 = false := by
            have h1 : P.other.sendsIn c.1.1 = true := by rw [← hpos_c, ← hsnd]; exact hsnd_sends
            rw [AuthL9.sendsIn_other, Bool.not_eq_true'] at h1; exact h1
          have hle_other : c.1.1 ≤ es.g.epoch P.other := by rw [← hpos_c, ← hsnd]; exact hle_snd
          have hle_P1 : c.1.1 ≤ es.g.epoch P + 1 := by
            have hle2 := hsb.baseSync.epoch_le P.other; dsimp only at hle2; rw [Party.other_other] at hle2; omega
          by_cases hstep : c.1.1 = es.g.epoch P + 1
          · have heq_other : es.g.epoch P + 1 = es.g.epoch P.other :=
              hsb.baseSync.epoch_eq_of_deliver_step hmem hsnd (by rw [hct]; exact hstep)
            obtain ⟨T_t, I_t, hcache, hT_other, hl_msg, hI, hagr⟩ := hsb.baseSync.cka_step P heq_other
            dsimp only at hcache hT_other hl_msg hI hagr
            have hcT : c.1.2 = some T_t := by rw [← hct, hTcur (by rw [hsnd]; omega), hsnd, hT_other]
            have hcache' : es.h.base.cache c.1.1 = some (T_t, I_t) := by rwa [hstep, heq_other]
            obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_new_honest cka prng fs 1 (some (l - 1)) tStarHk
              (rec := some r) hsb.baseSync hnsend hstep hcT hcache' hI
            have hsm_rcv : (scheme cka prng fs lam).receive = receive cka prng fs := rfl
            dsimp only at hrcvL hrcvR
            rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
            cases hfs : fs.receive (fs.initReceiver (prng.up (es.g.st P).root I_t).2) c.1 c.2 with
            | none => simp [ih (some .rejected) hs]
            | some val =>
              rcases val with ⟨v', i', m'⟩
              have hpos_ep : r.pos.epoch = es.g.epoch P + 1 := by omega
              have hnsend_pos : P.sendsIn r.pos.epoch = false := by rwa [hpos_c]
              rw [hcommitE_eq]
              have hcom := commitE_new_shifted cka prng fs (pos := r.pos)
                (prng.up (es.g.st P).root I_t).1 (Function.update (es.g.st P).vR c.1.1 (some v'))
                hsb hpos_ep heq_other T_t (hl_msg (l - 1) rfl)
              have hsync := hAccNew hs P (prng.up (es.g.st P).root I_t).1
                (Function.update (es.g.st P).vR c.1.1 (some v')) r.pos
                hpos_ep heq_other hnsend_pos T_t hagr
              dsimp only at hcom hsync; rw [hpos_c] at hcom hsync
              simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
                simulateQ_bind, hcom, StateT.run_modify, simulateQ_pure, hch_eq]
              exact ih _ hsync
          · have hle_P : c.1.1 ≤ es.g.epoch P := by omega
            obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_same_epoch cka prng fs 1 (some (l - 1)) tStarHk
              (rec := some r) hsb.baseSync hnsend hle_P
            have hsm_rcv : (scheme cka prng fs lam).receive = receive cka prng fs := rfl
            dsimp only at hrcvL hrcvR
            rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
            cases hv : (es.g.st P).vR c.1.1 with
            | none => simp [ih (some .rejected) hs]
            | some v =>
              simp only []
              cases hfs : fs.receive v c.1 c.2 with
              | none => simp [ih (some .rejected) hs]
              | some val =>
                rcases val with ⟨v', i', m'⟩
                have hcom := commitE_same_shifted cka prng fs l tStarHk (P := P)
                  (new := { es.g.st P with vR := Function.update (es.g.st P).vR c.1.1 (some v') })
                  (pos := r.pos) (es := es) (sc := sc) rfl
                have hsync := hAccSame hs P (Function.update (es.g.st P).vR c.1.1 (some v')) r.pos (by omega)
                simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
                  simulateQ_bind, hcom, StateT.run_modify, simulateQ_pure, hch_eq]
                exact ih _ hsync
    · -- inject
      exact step_inject_shiftedGen cka prng fs lam Δ l qep tStar tStarHk tStarSync
        trivL trivR outL outR Sync @hToBase @hTrivEq @hTrivNew @hWin @hAccSame @hInjDishonest
        P c k hs @ih
    · -- corr
      dsimp only [implL, implR, fullImplBaseDFShiftedGen, implEDFShiftedGen,
        QueryImpl.add_apply, corrImplShiftedPaper, corrEShiftedPaper]
      have hca : s.corrAllowedPaper P = es.g.corrAllowedPaper P := by rw [hsb.baseSync.s_eq]; rfl
      simp only [habort, Bool.false_or, hwin, hca, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hguard : (es.g.win || !es.g.corrAllowedPaper P) = true
      · simp [hguard, ih none hs]
      · simp only [hguard, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind]
        have hwin_f : es.g.win = false := by cases hw : es.g.win <;> simp [hw] at hguard ⊢
        by_cases hd : ((Policy.mk true (some (l - 1)) tStar).leakDoom es.g (afterCorrShifted l es.g P) ||
            (Policy.mk true (some (l - 1)) tStar).corrDoom es.g P) = true
        · rw [hDoomCorr hs P hwin_f hd]; exact zero_le
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          have hld : (Policy.mk true (some (l - 1)) tStar).leakDoom es.g (afterCorrShifted l es.g P) = false := by
            cases h : (Policy.mk true (some (l - 1)) tStar).leakDoom es.g (afterCorrShifted l es.g P) <;> simp [h] at hd ⊢
          have hcd : (Policy.mk true (some (l - 1)) tStar).corrDoom es.g P = false := by
            cases h : (Policy.mk true (some (l - 1)) tStar).corrDoom es.g P <;> simp [h] at hd ⊢
          have hγ := hsb.baseSync.γ_eq P; dsimp only at hγ
          have hst_eq : realParty (es.g.st P) (s.st P).γ (es.g.st P).root (es.g.st P).vS (es.g.st P).vR = s.st P := by
            rw [hsb.baseSync.s_eq]; rfl
          by_cases hloc : AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) = true
          · simp only [hloc, ↓reduceIte] at hγ
            simp only [hooksCKAShifted, hγ, pure_bind, hst_eq, liftH_run, StateT.run_bind,
              StateT.run_modify, StateT.run_pure, simulateQ_pure]
            exact ih (some (s.st P)) (hCorrSync hs P)
          · simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hγ
            rcases hCorrNonLoc hs P (k (some (s.st P))) hwin_f hld hcd (Bool.eq_false_iff.mpr hloc) with hle_ep | hzero
            · have htcur := hsb.baseSync.st_tcur P; dsimp only at htcur
              have hle_tcur : (es.g.st P).tcur + 1 ≤ l := by rw [htcur]; exact hle_ep
              have hpre := hsb.γPre_eq P hle_ep
              simp only [hooksCKAShifted, hγ, hle_tcur, ↓reduceIte, hpre, liftH_run,
                StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hst_eq,
                StateT.run_modify, simulateQ_pure]
              exact ih (some (s.st P)) (hCorrSync hs P)
            · rw [hzero]; exact zero_le
    · -- deliverForge
      exact step_deliverForge_shiftedGen cka prng fs lam Δ l qep tStar tStarHk tStarSync
        trivL trivR outL outR Sync @hToBase @hTrivEq @hWin @hAccSame @hAccNew
        P c c' k hs @ih

theorem lemma9_df_shifted_init_core (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (l : ℕ) (hl : 1 ≤ l)
    (implL : QueryImpl (ASpecDF) (StateT (GameState (PartyState Γ T Sig SS RS) M (Header T × E)) ProbComp))
    (outL : GameState (PartyState Γ T Sig SS RS) M (Header T × E) → Bool)
    (implR : QueryImpl (ASpecDF)
      (StateT (EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I))
        (OracleComp (unifSpec + CKA.spec Γ CCoins T I))))
    (outR : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I) → Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hstep : ∀ kr kc,
      let out := prng.up (prng.init kr) lam
      let vp := mkParties (T := T) none none out.1 (fs.initSender out.2) (fs.initReceiver out.2)
      let g₀ : Ctx (Option Γ) T Sig SS RS M E :=
        { st := fun P => match P with | .A => vp.1 | .B => vp.2, b := false }
      let h₀ : CKAStateShifted Γ T I :=
        { base := {}
          γPre := fun P => match P with | .A => some (cka.initA kc) | .B => some (cka.initB kc) }
      𝒟[runLDFShiftedGen implL outL A (initState (scheme cka prng fs lam) (kr, kc) false)] {true} ≤
        𝒟[runRDFShiftedGen cka l implR outR A { g := g₀, h := h₀ } (CKA.initState cka kc false)] {true}) :
    𝒟[$ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
        runLDFShiftedGen implL outL A (initState (scheme cka prng fs lam) (kr, kc) false)] {true} ≤
      𝒟[CKA.branch cka 1 (l + 1) false (show CKA.AdversaryComp Γ CCoins T I Bool from do
          match ← (do
            let (vpOpt, h₁) ← (initCKAShifted cka prng fs lam l).run {}
            match vpOpt with
            | none => return none
            | some (vpA, vpB) =>
              let g₀ : GameState (VP (Option Γ) T Sig SS RS) M (Header T × E) :=
                { st := fun | .A => vpA | .B => vpB, b := false }
              let res ← (simulateQ implR A).run { g := g₀, h := h₁, abort := false }
              return some res) with
          | none => return false
          | some (_, es) => return outR es)] {true} := by
  unfold CKA.branch initCKAShifted
  simp only [hl, ↓reduceIte, liftCShifted, setγPreShifted, StateT.run'_eq, StateT.run_bind,
    StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc,
    simulateQ_bind, simulateQ_pure, AuthL9.simulateQ_sampleT_run, map_bind]
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ KR) ($ᵗ KC)]
  refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun kc _ => ?_
  refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun kr _ => ?_
  have hall : (CKA.initState cka kc false).allowCorr (l + 1) = true :=
    allowCorr_initState_of_one_le cka kc false hl
  have hstA : (CKA.initState cka kc false).st .A = cka.initA kc := rfl
  have hstB : (CKA.initState cka kc false).st .B = cka.initB kc := rfl
  have hγPre_init :
      Function.update (Function.update (fun _ : Party => (none : Option Γ)) .A (some (cka.initA kc)))
        .B (some (cka.initB kc)) =
      (fun P => match P with | .A => some (cka.initA kc) | .B => some (cka.initB kc)) := by
    funext P; cases P <;> rfl
  simp only [CKA.corrQuery, AuthL9.simulateQ_query_eq, QueryImpl.add_apply, CKA.oracleImpl,
    CKA.corrImpl, hall, Bool.true_or, ↓reduceIte, StateT.run_bind, StateT.run_get,
    StateT.run_pure, pure_bind, hstA, hstB, hγPre_init]
  refine (hstep kr kc).trans ?_
  simp only [runRDFShiftedGen, bind_pure_comp, map_pure]; exact le_rfl

/-- Shifted-paper Lemma 9 for `DeliverForge` at `t_CKA = l + 1` and `Δcka = 1`. -/
theorem lemma9_df_shifted_paper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l tStar : ℕ)
    (hc : cka.Correct) (hl : 1 ≤ l)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hnbc : AuthL9DFDir2.NoBadCoinsDF A) :
    forgeGuessedAdvantageShiftedPaper (scheme cka prng fs lam) (2 + 1) qep sameHdrScheme l tStar A ≤
      𝒟[CKA.branch cka 1 (l + 1) false
        (redCKAAuthDFShiftedPaper cka prng fs lam 1 qep l tStar A)] {true} := by
  by_cases hvg : lastLeakGuessAdmissible 2 (some l) tStar = true
  · have hfg : forgeGameGuessedShiftedPaper (scheme cka prng fs lam) (2 + 1) qep sameHdrScheme l tStar A =
        ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
          runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) (2 + 1) l qep tStar (fun s => s.trivial (2 + 1)))
            (fun s => s.win && authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar s) A
            (initState (scheme cka prng fs lam) (kr, kc) false)) := by
      unfold forgeGameGuessedShiftedPaper runBaseDFShiftedPaper runLDFShiftedGen
      rw [fullImplBaseDFShiftedPaper_eq_gen]
      simp only [uniformSample, SampleableType.selectElem, seq_eq_bind_map, map_eq_bind_pure_comp,
        Function.comp_apply, pure_bind, bind_assoc]
    have hred : redCKAAuthDFShiftedPaper cka prng fs lam 1 qep l tStar A =
        (show CKA.AdversaryComp Γ CCoins T I Bool from do
          match ← (do
            let (vpOpt, h₁) ← (initCKAShifted cka prng fs lam l).run {}
            match vpOpt with
            | none => return none
            | some (vpA, vpB) =>
              let g₀ : GameState (VP (Option Γ) T Sig SS RS) M (Header T × E) :=
                { st := fun | .A => vpA | .B => vpB, b := false }
              let res ← (simulateQ (implEDFShiftedGen cka prng fs (2 + 1) l qep tStar tStar (fun s => s.trivial (2 + 1))) A).run { g := g₀, h := h₁, abort := false }
              return some res) with
          | none => return false
          | some (_, es) => return authOut (2 + 1) ⟨true, some (l - 1), tStar⟩ es) := by
      unfold redCKAAuthDFShiftedPaper authSimDFShiftedPaper engRunDFShiftedPaper
      dsimp only; rw [implEDFShiftedPaper_eq_gen]
      congr 1
      · congr 1; funext ⟨vpOpt, h₁⟩; rcases vpOpt with _ | ⟨vpA, vpB⟩ <;> rfl
      · funext r; rcases r with _ | ⟨_, es⟩ <;> rfl
    unfold forgeGuessedAdvantageShiftedPaper; rw [hfg, hred]
    refine lemma9_df_shifted_init_core cka prng fs lam l hl _ _ _ _ A fun kr kc => ?_
    refine runLDFShiftedGen_le_runRDFShiftedGen cka prng fs lam (2 + 1) l qep tStar tStar tStar
      (fun s => s.trivial (2 + 1)) (fun s => s.trivial (2 + 1))
      (fun s => s.win && authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar s)
      (authOut (2 + 1) ⟨true, some (l - 1), tStar⟩) (Sync9Shifted cka l tStar)
      (fun hs => hs)
      (fun {s es sc} hs ho => by
        have hab : es.abort = false := hs.baseSync.no_abort
        have hwin : s.win = es.g.win := by rw [hs.baseSync.s_eq]; rfl
        have hok : authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar s =
            authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar es.g := by rw [hs.baseSync.s_eq]; rfl
        simp only [authOut, hab, Bool.not_false, Bool.true_and, ← hwin, ← hok]; exact ho)
      (fun hs pos => by rw [hs.baseSync.s_eq]; rfl)
      (fun hs P i' hsafe => hs.baseSync.trivial_false_of_safeInj (P := P) hsafe (by dsimp; omega))
      (fun hs => sync9Shifted_win hs true)
      (fun hs P vR' pos hpos => sync9Shifted_accept_same hs (P := P) vR' (pos := pos) hpos)
      (fun hs P σ' vR' pos ht heq hns T_t hagr => sync9Shifted_accept_new hs (P := P) σ' vR' (pos := pos) ht heq hns T_t hagr)
      (fun hs P m hw => AuthL9.transmitImpl_run_eq cka prng fs lam 1 qep (some (l - 1)) tStar (P := P) (m := m) (r := none) hs.baseSync hw)
      (fun {s es sc} hs P m coins s₁ hw hep hld oa' => by
        obtain ⟨hwin1, htr1, _, htL1, htL2⟩ := hs.baseSync.epMgmt_tL_inv hep
        let out := send cka prng fs (s.st P) m coins
        have hdoom : DoomedAuthShiftedK4Free l tStar
            ((AuthL9.realGS sc s₁).record (2 + 1) P out.1
              ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false) := by
          rcases doomed12_of_leakDoom_epMgmt_core (Δ := 2 + 1) (P := P) (by omega) (hw ▸ hwin1) htr1 htL1 htL2
            (fun r' hr' => ⟨(hs.baseSync.trans_inv r' hr').2.1, (hs.baseSync.trans_inv r' hr').2.2.1⟩)
            hld out.1 m out.2 false with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        have hEq : runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) (2 + 1) l qep tStar (fun s => s.trivial (2 + 1)))
            (fun s => s.win && authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar s) oa' =
            runLDFShiftedPaper cka prng fs lam qep l tStar oa' := by
          funext s'; unfold runLDFShiftedGen runLDFShiftedPaper; rw [fullImplBaseDFShiftedPaper_eq_gen]
        dsimp only; rw [hEq]
        exact evalDist_runLDFShiftedPaper_true_eq_zero_of_doomed cka prng fs lam qep l tStar oa' _ hdoom)
      (fun hs P hns vS' m e => sync9Shifted_send_same hs (P := P) hns vS' m e false)
      (fun hs P s₁ hsend hep coins m => sync9Shifted_send_new prng fs hs (P := P) hsend (s₁ := s₁) hep coins m false)
      (fun hs P => sync9Shifted_corr hs P)
      (fun {s es sc} hs P hw hd oa' => by
        have hdoom : DoomedAuthShiftedK4Free l tStar (afterCorrShifted l s P) := by
          rcases doomed123_of_corr_doom_core hs.baseSync.s_eq hw hs.baseSync.tL_none hs.baseSync.tL_some
            (fun r' hr' => ⟨(hs.baseSync.trans_inv r' hr').2.1, (hs.baseSync.trans_inv r' hr').2.2.1⟩) hd with
            h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
        have hEq : runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) (2 + 1) l qep tStar (fun s => s.trivial (2 + 1)))
            (fun s => s.win && authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar s) oa' =
            runLDFShiftedPaper cka prng fs lam qep l tStar oa' := by
          funext s'; unfold runLDFShiftedGen runLDFShiftedPaper; rw [fullImplBaseDFShiftedPaper_eq_gen]
        rw [hEq]
        exact evalDist_runLDFShiftedPaper_true_eq_zero_of_doomed cka prng fs lam qep l tStar oa' _ hdoom)
      (fun {s es sc} hs P _ _ hld hcd hloc => Or.inl (by
        by_contra hnot
        have hhl := hs.hl
        have hloc' : es.g.epoch P < (l - 1) + 2 + 1 := by simpa [AuthL9.isLocal] using hloc
        have hafter := afterCorrShifted_eq_afterCorr_of_not l es.g P (fun ⟨_, h⟩ => hnot h)
        rw [hafter] at hld
        have hall := hs.baseSync.allowCorr_of_corr rfl hloc' hld hcd
        have hscP := hs.baseSync.sc_epoch (l - 1) rfl P; dsimp only at hscP
        unfold CKA.GameState.allowCorr at hall; simp only [decide_eq_true_eq] at hall
        have hsc_le : sc.epoch P ≤ max (sc.epoch .A) (sc.epoch .B) := by cases P <;> simp
        omega))
      (fun {s es sc} hs P c Tn k _ hsafe hnsend hstep hc2 hhon htriv_f ih => by
        have htriv_eq : ∀ pos, s.trivial (2 + 1) pos = es.g.trivial (2 + 1) pos := fun pos => by rw [hs.baseSync.s_eq]; rfl
        by_cases htStar : c.1.1 = tStar
        · by_cases hloc : AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) = true
          · obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_new_dishonest_tStar_local cka prng fs 1 (some (l - 1)) tStar
              (rec := none) hs.baseSync hnsend hstep hc2 hhon htStar hloc
            dsimp only at hrcvL hrcvR
            rw [hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
            cases fs.receive (fs.initReceiver (prng.up (es.g.st P).root (cka.receive (s.st P).γ Tn).2).2) c.1 c.2 with
            | none => simp [ih (some .rejected) hs]
            | some val =>
              rcases val with ⟨v', i', m'⟩
              simp only [htriv_eq, htriv_f, Bool.false_eq_true, ↓reduceIte]
              by_cases hqep : qep + 1 < c.1.1
              · simp [hqep, ih (some .rejected) hs]
              · have hfull : (c.1.1 == tStar) = true := beq_iff_eq.mpr htStar
                simp only [hqep, ↓reduceIte, hfull, StateT.run_bind, StateT.run_modify,
                  pure_bind, StateT.run_pure, simulateQ_pure]
                exact ih (some .rejected) (sync9Shifted_win hs true)
          · have hd4 : Doomed4ShiftedStrong l tStar s := by
              rcases hs.baseSync.doomed4_or_local_of_safeInj_tStar hsafe (P := P) (by dsimp only; omega) with h | ⟨l', hl', hnl, _, _⟩
              · exact False.elim (hloc h)
              · injection hl' with hl'; subst hl'
                have hvg' := hs.baseSync.valid; simp only [lastLeakGuessAdmissible, healedBy, decide_eq_true_eq] at hvg'
                have hle1 := hs.baseSync.epoch_le P; dsimp only at hle1; have hhl := hs.hl
                refine ⟨hs.hl, by omega, hnl, ?_, ?_⟩ <;>
                  (rw [hs.baseSync.s_eq]; cases P <;> simp [AuthL9.realGS, Party.other] at hle1 hstep htStar ⊢ <;> omega)
            have hdoom : DoomedAuthShiftedK4Free l tStar s := Or.inr (Or.inr (Or.inr hd4))
            have hEq : ∀ (oa' : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) Bool) s',
                runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) (2 + 1) l qep tStar (fun s => s.trivial (2 + 1)))
                  (fun s => s.win && authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar s) oa' s' =
                runLDFShiftedPaper cka prng fs lam qep l tStar oa' s' := fun oa' s' => by
              unfold runLDFShiftedGen runLDFShiftedPaper; rw [fullImplBaseDFShiftedPaper_eq_gen]
            cases hrcvL : receive cka prng fs (s.st P) c with
            | none =>
              simp only [pure_bind]
              rw [hEq, evalDist_runLDFShiftedPaper_true_eq_zero_of_doomed cka prng fs lam qep l tStar _ s hdoom]
              exact zero_le
            | some val =>
              rcases val with ⟨st', t', i', m'⟩; dsimp only
              have ht' : t' = c.1.1 := AuthL9.receive_t_eq cka prng fs hrcvL; subst ht'
              simp only [htriv_eq, htriv_f, Bool.false_eq_true, ↓reduceIte]
              by_cases hqep : qep + 1 < c.1.1
              · simp only [hqep, ↓reduceIte, pure_bind]
                rw [hEq, evalDist_runLDFShiftedPaper_true_eq_zero_of_doomed cka prng fs lam qep l tStar _ s hdoom]
                exact zero_le
              · have hfull : (c.1.1 == tStar) = true := beq_iff_eq.mpr htStar
                simp only [hqep, ↓reduceIte, hfull, pure_bind]
                have hdoom' : DoomedAuthShiftedK4Free l tStar { s with win := true } :=
                  Or.inr (Or.inr (Or.inr hd4))
                rw [hEq, evalDist_runLDFShiftedPaper_true_eq_zero_of_doomed cka prng fs lam qep l tStar _ _ hdoom']
                exact zero_le
        · have hrcvR := AuthL9.vRecv_new_dishonest_ne cka prng fs 1 (some (l - 1)) tStar
            (rec := none) hs.baseSync hnsend hstep hc2 hhon htStar
          dsimp only at hrcvR; rw [StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]
          simp only [pure_bind, StateT.run_pure, simulateQ_pure]
          cases hrcvL : receive cka prng fs (s.st P) c with
          | none => simp [ih (some .rejected) hs]
          | some res =>
            rcases res with ⟨st', t', i', m'⟩
            have ht' : t' = c.1.1 := AuthL9.receive_t_eq cka prng fs hrcvL; subst ht'
            have hfull : (c.1.1 == tStar) = false := beq_false_of_ne htStar
            simp only [htriv_eq, htriv_f, hfull, Bool.false_eq_true, ↓reduceIte]
            by_cases hqep : qep + 1 < c.1.1 <;> simp [hqep, ih (some .rejected) hs])
      hnbc (sync9Shifted_init cka prng fs lam hc hl hvg kr kc)
  · have hvg_f : lastLeakGuessAdmissible (2 + 1) (some (l - 1)) tStar = false := by
      rw [validGuess_three_sub_one_eq_validGuess_two hl]; exact Bool.eq_false_iff.mpr hvg
    have hzero : forgeGuessedAdvantageShiftedPaper (scheme cka prng fs lam) (2 + 1) qep sameHdrScheme l tStar A = 0 := by
      unfold forgeGuessedAdvantageShiftedPaper forgeGameGuessedShiftedPaper; simp only []
      refine AuthL9.evalDist_true_eq_zero_of_support _ _ fun res _ => by simp [authLosingConditionsAvoided, hvg_f]
    rw [hzero]; exact zero_le

end AuthL9ShiftedPaper

end CryptoGames.SM.Construction.DeliverForge
