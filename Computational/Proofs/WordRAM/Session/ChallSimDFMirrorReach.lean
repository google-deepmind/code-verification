/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem1Reductions  -- proof-setup: allow-public-import Thm1.Mirror appears in the exported MirrorReach invariant

/-!
# `MirrorReach`: Source-Level Size Invariant on `Thm1.Mirror` for `challSimDF'Paper`

Untrusted. Re-implements (on a clean base) the `MirrorReach` invariant and its step-preservation
lemmas (`init`, `mono`, `record`, `accept_take`, `afterCorr`, `inTransit_mem`). Every list and
counter of the mirror state is bounded by the remaining query fuel `k`. This is the source-level
`σA` invariant that the KIT `compilePureAuxRed` SessOK layer lifts to `FitsReach` on the compiled
`challSimDF'PaperAtomicProg` state.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach

open CryptoGames (Party)
open CryptoGames.SM (Pos Record GameState maxOpt)

section MirrorReach

/-- Reachability invariant at remaining query fuel `k ≤ qFuel` for the `challSim` / `privRedB` /
`challSimDF` / `challSimDF'Paper` mirror state `st : CryptoGames.SM.Thm1.Mirror Msg C`. -/
structure MirrorReach {Msg C : Type} (MsgOK : Msg → Prop) (CtOK : C → Prop)
    (B₀ qep qFuel k : ℕ) (st : CryptoGames.SM.Thm1.Mirror Msg C) : Prop where
  k_le : k ≤ qFuel
  trans_le : st.trans.length + k ≤ qFuel
  chall_le : st.chall.length + k ≤ qFuel
  leaks_le : st.leaks.length + k ≤ qFuel
  corrs_le : st.corrs.length + k ≤ qFuel
  comp_le : st.comp.length ≤ (qFuel - k) * qFuel
  epoch_le : ∀ P, st.epoch P ≤ max qep B₀
  idx_le : ∀ P, st.idx P + k ≤ qFuel
  tL_ok : ∀ l, st.tL = some l → l ≤ max qep B₀
  leaks_ok : ∀ l ∈ st.leaks, l ≤ max qep B₀
  corrs_ok : ∀ x ∈ st.corrs, x.2 ≤ max qep B₀
  maxAcc_le : ∀ P t, st.maxAcc P t ≤ max qFuel B₀
  trans_ok : ∀ r ∈ st.trans, r.pos.epoch ≤ qep ∧ r.pos.idx ≤ qFuel ∧ MsgOK r.msg ∧ CtOK r.ct
  chall_pos : ∀ pos ∈ st.chall, pos.epoch ≤ qep ∧ pos.idx ≤ qFuel
  comp_pos : ∀ pos ∈ st.comp, pos.epoch ≤ qep ∧ pos.idx ≤ qFuel

namespace MirrorReach

variable {Msg C : Type} {MsgOK : Msg → Prop} {CtOK : C → Prop} {B₀ qep qFuel : ℕ}

theorem init (b : Bool) :
    MirrorReach MsgOK CtOK B₀ qep qFuel qFuel
      ({ st := fun _ => (), b := b } : CryptoGames.SM.Thm1.Mirror Msg C) where
  k_le := le_rfl
  trans_le := by simp
  chall_le := by simp
  leaks_le := by simp
  corrs_le := by simp
  comp_le := by simp
  epoch_le _ := Nat.zero_le _
  idx_le _ := by simp
  tL_ok _ h := by cases h
  leaks_ok _ h := by cases h
  corrs_ok _ h := by cases h
  maxAcc_le _ _ := Nat.zero_le _
  trans_ok _ h := by cases h
  chall_pos _ h := by cases h
  comp_pos _ h := by cases h

theorem mono {k₁ k₂ : ℕ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hk : k₂ ≤ k₁) (hs : MirrorReach MsgOK CtOK B₀ qep qFuel k₁ st) :
    MirrorReach MsgOK CtOK B₀ qep qFuel k₂ st where
  k_le := le_trans hk hs.k_le
  trans_le := by have := hs.trans_le; omega
  chall_le := by have := hs.chall_le; omega
  leaks_le := by have := hs.leaks_le; omega
  corrs_le := by have := hs.corrs_le; omega
  comp_le := le_trans hs.comp_le (Nat.mul_le_mul_right qFuel (Nat.sub_le_sub_left hk qFuel))
  epoch_le := hs.epoch_le
  idx_le P := by have := hs.idx_le P; omega
  tL_ok := hs.tL_ok
  leaks_ok := hs.leaks_ok
  corrs_ok := hs.corrs_ok
  maxAcc_le := hs.maxAcc_le
  trans_ok := hs.trans_ok
  chall_pos := hs.chall_pos
  comp_pos := hs.comp_pos

private theorem maxOpt_le_of_tL_ok {tL : Option ℕ} {l B : ℕ}
    (htL : ∀ l₀, tL = some l₀ → l₀ ≤ B) (hl : l ≤ B) :
    maxOpt tL l ≤ B := by
  cases tL with
  | none => exact hl
  | some l₀ => exact max_le (htL l₀ rfl) hl

private theorem epMgmt_props {Δ : ℕ} {st s₁ : CryptoGames.SM.Thm1.Mirror Msg C}
    {P : Party} {bad : Bool} {k : ℕ}
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel k st)
    (hep : st.epMgmt Δ qep P bad = some s₁) :
    s₁.epoch P ≤ qep ∧
      (∀ Q, s₁.epoch Q ≤ max qep B₀) ∧
      (∀ Q, s₁.idx Q ≤ st.idx Q) ∧
      s₁.trans = st.trans ∧
      s₁.chall = st.chall ∧
      s₁.comp = st.comp ∧
      s₁.corrs = st.corrs ∧
      s₁.maxAcc = st.maxAcc ∧
      s₁.leaks.length ≤ st.leaks.length + 1 ∧
      (∀ l, s₁.tL = some l → l ≤ max qep B₀) ∧
      (∀ l ∈ s₁.leaks, l ≤ max qep B₀) := by
  unfold GameState.epMgmt at hep
  by_cases hsend : P.sendsIn (st.epoch P + 1)
  · by_cases hcap₁ : qep < st.epoch P + 1
    · simp [hsend, hcap₁] at hep
    · have hepP : st.epoch P + 1 ≤ qep := by omega
      have hepMax : st.epoch P + 1 ≤ max qep B₀ := le_trans hepP (le_max_left qep B₀)
      by_cases hlk : (bad && !(st.safeCh Δ P)) = true
      · simp only [hsend, ↓reduceIte, hcap₁, hlk, Option.some.injEq] at hep
        subst hep
        have hm := maxOpt_le_of_tL_ok hs.tL_ok hepMax
        refine ⟨by simp [GameState.leak, hepP], fun Q => ?_, fun Q => ?_,
          rfl, rfl, rfl, rfl, rfl, by simp [GameState.leak], ?_, ?_⟩
        · by_cases hQP : Q = P
          · subst hQP; simp [GameState.leak, hepMax]
          · simp [GameState.leak, Function.update_of_ne hQP, hs.epoch_le Q]
        · by_cases hQP : Q = P
          · subst hQP; simp
          · simp [GameState.leak, Function.update_of_ne hQP]
        · intro l hl
          simp only [GameState.leak, Option.some.injEq] at hl
          subst hl; exact hm
        · intro l hl
          simp only [GameState.leak, List.mem_cons] at hl
          rcases hl with rfl | hl
          · exact hm
          · exact hs.leaks_ok l hl
      · simp only [Bool.not_eq_true] at hlk
        simp only [hsend, ↓reduceIte, hcap₁, hlk, Bool.false_eq_true, Option.some.injEq] at hep
        subst hep
        refine ⟨by simp [hepP], fun Q => ?_, fun Q => ?_,
          rfl, rfl, rfl, rfl, rfl, Nat.le_succ _, hs.tL_ok, hs.leaks_ok⟩
        · by_cases hQP : Q = P
          · subst hQP; simp [hepMax]
          · simp [Function.update_of_ne hQP, hs.epoch_le Q]
        · by_cases hQP : Q = P
          · subst hQP; simp
          · simp [Function.update_of_ne hQP]
  · by_cases hcap₂ : qep < st.epoch P
    · simp [hsend, hcap₂] at hep
    · simp only [hsend, Bool.false_eq_true, ↓reduceIte, hcap₂, Option.some.injEq] at hep
      subst hep
      exact ⟨by omega, hs.epoch_le, fun _ => le_rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_succ _, hs.tL_ok, hs.leaks_ok⟩

/-- `epMgmt` preserves the invariant, consuming one unit of fuel (it may append one leak). -/
theorem epMgmt {Δ n : ℕ} {st s₁ : CryptoGames.SM.Thm1.Mirror Msg C} {P : Party} {bad : Bool}
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel (n + 1) st)
    (hep : st.epMgmt Δ qep P bad = some s₁) :
    MirrorReach MsgOK CtOK B₀ qep qFuel n s₁ := by
  obtain ⟨_, hepQ, hidxQ, htr, hch, hcp, hcr, hma, hlkLen, htL, hlks⟩ := epMgmt_props hs hep
  exact
    { k_le := by have := hs.k_le; omega
      trans_le := by rw [htr]; have := hs.trans_le; omega
      chall_le := by rw [hch]; have := hs.chall_le; omega
      leaks_le := by have := hs.leaks_le; omega
      corrs_le := by rw [hcr]; have := hs.corrs_le; omega
      comp_le := by
        rw [hcp]
        exact le_trans hs.comp_le (Nat.mul_le_mul_right qFuel (by omega))
      epoch_le := hepQ
      idx_le := fun Q => by have := hidxQ Q; have := hs.idx_le Q; omega
      tL_ok := htL
      leaks_ok := hlks
      corrs_ok := by rw [hcr]; exact hs.corrs_ok
      maxAcc_le := by rw [hma]; exact hs.maxAcc_le
      trans_ok := by rw [htr]; exact hs.trans_ok
      chall_pos := by rw [hch]; exact hs.chall_pos
      comp_pos := by rw [hcp]; exact hs.comp_pos }

theorem record {Δ n : ℕ} {st s₁ : CryptoGames.SM.Thm1.Mirror Msg C}
    {P : Party} {bad isChall : Bool} {m : Msg} {c : C}
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel (n + 1) st)
    (hep : st.epMgmt Δ qep P bad = some s₁)
    (hm : MsgOK m) (hc : CtOK c) :
    MirrorReach MsgOK CtOK B₀ qep qFuel n
      (s₁.record Δ P () ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ isChall) := by
  obtain ⟨hepP, hepQ, hidxQ, htr, hch, hcp, hcr, hma, hlkLen, htL, hlks⟩ :=
    epMgmt_props hs hep
  have hn : n + 1 ≤ qFuel := hs.k_le
  have hidxP : s₁.idx P + (n + 1) ≤ qFuel := by
    have := hidxQ P; have := hs.idx_le P; omega
  have hpos : (⟨P, s₁.epoch P, s₁.idx P + 1⟩ : Pos).epoch ≤ qep ∧
      (⟨P, s₁.epoch P, s₁.idx P + 1⟩ : Pos).idx ≤ qFuel := ⟨hepP, by dsimp; omega⟩
  have hcomp1 : (qFuel - (n + 1)) * qFuel + 1 ≤ (qFuel - n) * qFuel := by
    have hsub : qFuel - n = (qFuel - (n + 1)) + 1 := by omega
    rw [hsub, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (by omega) _
  refine
    { k_le := by omega
      trans_le := by simp only [GameState.record, List.length_cons, htr]; have := hs.trans_le; omega
      chall_le := by
        simp only [GameState.record, hch]
        cases isChall <;> simp <;> (have := hs.chall_le; omega)
      leaks_le := by simp only [GameState.record]; have := hs.leaks_le; omega
      corrs_le := by simp only [GameState.record, hcr]; have := hs.corrs_le; omega
      comp_le := by
        simp only [GameState.record, hcp]
        have h0 := hs.comp_le
        split_ifs
        · exact le_trans h0 (by omega)
        · simp only [List.length_cons]; omega
      epoch_le := hepQ
      idx_le := fun Q => by
        simp only [GameState.record]
        by_cases hQP : Q = P
        · subst hQP; simp; omega
        · simp only [Function.update_of_ne hQP]
          have := hidxQ Q; have := hs.idx_le Q; omega
      tL_ok := htL
      leaks_ok := hlks
      corrs_ok := by simpa only [GameState.record, hcr] using hs.corrs_ok
      maxAcc_le := by simpa only [GameState.record, hma] using hs.maxAcc_le
      trans_ok := fun r hr => by
        simp only [GameState.record, htr, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact ⟨hpos.1, hpos.2, hm, hc⟩
        · exact hs.trans_ok r hr
      chall_pos := fun pos hp => by
        simp only [GameState.record, hch] at hp
        split_ifs at hp
        · simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hpos
          · exact hs.chall_pos pos hp
        · exact hs.chall_pos pos hp
      comp_pos := fun pos hp => by
        simp only [GameState.record, hcp] at hp
        split_ifs at hp
        · exact hs.comp_pos pos hp
        · simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hpos
          · exact hs.comp_pos pos hp }

theorem accept_take {n K : ℕ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel (n + 1) st)
    (P : Party) (pos : Pos)
    (hep : pos.epoch ≤ max qep B₀) (hidx : pos.idx ≤ max qFuel B₀) :
    MirrorReach MsgOK CtOK B₀ qep qFuel n
      ({ st with comp := st.comp.take K }.accept P () pos) := by
  have hn : n + 1 ≤ qFuel := hs.k_le
  have hcompSub : (qFuel - (n + 1)) * qFuel ≤ (qFuel - n) * qFuel :=
    Nat.mul_le_mul_right qFuel (by omega)
  refine
    { k_le := by omega
      trans_le := by
        simp only [GameState.accept, GameState.delete]
        have hlen := List.length_filter_le (fun r : Record Msg C => r.pos != pos) st.trans
        have := hs.trans_le; omega
      chall_le := by
        simp only [GameState.accept, GameState.delete]
        have hlen := List.length_filter_le (· != pos) st.chall
        have := hs.chall_le; omega
      leaks_le := by simp only [GameState.accept, GameState.delete]; have := hs.leaks_le; omega
      corrs_le := by simp only [GameState.accept, GameState.delete]; have := hs.corrs_le; omega
      comp_le := by
        simp only [GameState.accept, GameState.delete]
        have h1 := List.length_filter_le (· != pos) (st.comp.take K)
        have h2 : (st.comp.take K).length ≤ st.comp.length := by
          simp only [List.length_take]
          exact Nat.min_le_right K st.comp.length
        exact le_trans (le_trans h1 h2) (le_trans hs.comp_le hcompSub)
      epoch_le := fun Q => by
        simp only [GameState.accept, GameState.delete]
        by_cases hQP : Q = P
        · subst hQP
          simp only [Function.update_self]
          exact max_le (hs.epoch_le Q) hep
        · simp only [Function.update_of_ne hQP]
          exact hs.epoch_le Q
      idx_le := fun Q => by
        simp only [GameState.accept, GameState.delete]
        have := hs.idx_le Q; omega
      tL_ok := hs.tL_ok
      leaks_ok := hs.leaks_ok
      corrs_ok := hs.corrs_ok
      maxAcc_le := fun Q t => by
        simp only [GameState.accept, GameState.delete]
        split_ifs
        · exact max_le (hs.maxAcc_le Q t) hidx
        · exact hs.maxAcc_le Q t
      trans_ok := fun r hr => hs.trans_ok r (List.mem_of_mem_filter hr)
      chall_pos := fun p hp => hs.chall_pos p (List.mem_of_mem_filter hp)
      comp_pos := fun p hp => hs.comp_pos p (List.mem_of_mem_take (List.mem_of_mem_filter hp)) }

theorem afterCorr {n : ℕ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel (n + 1) st) (P : Party) :
    MirrorReach MsgOK CtOK B₀ qep qFuel n (st.afterCorr P) := by
  have hn : n + 1 ≤ qFuel := hs.k_le
  have hepAB : max (st.epoch .A) (st.epoch .B) ≤ max qep B₀ :=
    max_le (hs.epoch_le .A) (hs.epoch_le .B)
  have hm := maxOpt_le_of_tL_ok hs.tL_ok hepAB
  have hcompApp : st.trans.length + st.comp.length ≤ (qFuel - n) * qFuel := by
    have htr : st.trans.length ≤ qFuel := by have := hs.trans_le; omega
    have hcp := hs.comp_le
    have hsub : qFuel - n = (qFuel - (n + 1)) + 1 := by omega
    rw [hsub, Nat.add_mul, Nat.one_mul]
    omega
  refine
    { k_le := by omega
      trans_le := by
        simp only [GameState.afterCorr, GameState.leak]
        have := hs.trans_le; omega
      chall_le := by
        simp only [GameState.afterCorr, GameState.leak]
        have := hs.chall_le; omega
      leaks_le := by
        simp only [GameState.afterCorr, GameState.leak, List.length_cons]
        have := hs.leaks_le; omega
      corrs_le := by
        simp only [GameState.afterCorr, GameState.leak, List.length_cons]
        have := hs.corrs_le; omega
      comp_le := by
        simp only [GameState.afterCorr, GameState.leak, List.length_append, List.length_map]
        have hf := List.length_filter_le (fun r : Record Msg C => r.pos.sender == P.other) st.trans
        omega
      epoch_le := hs.epoch_le
      idx_le := fun Q => by
        simp only [GameState.afterCorr, GameState.leak]
        have := hs.idx_le Q; omega
      tL_ok := fun l hl => by
        simp only [GameState.afterCorr, GameState.leak, Option.some.injEq] at hl
        subst hl; exact hm
      leaks_ok := fun l hl => by
        simp only [GameState.afterCorr, GameState.leak, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact hm
        · exact hs.leaks_ok l hl
      corrs_ok := fun x hx => by
        simp only [GameState.afterCorr, GameState.leak, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hs.epoch_le P
        · exact hs.corrs_ok x hx
      maxAcc_le := hs.maxAcc_le
      trans_ok := hs.trans_ok
      chall_pos := hs.chall_pos
      comp_pos := fun pos hp => by
        simp only [GameState.afterCorr, GameState.leak, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨r, hr, rfl⟩ | hp
        · have htr := hs.trans_ok r (List.mem_of_mem_filter hr)
          exact ⟨htr.1, htr.2.1⟩
        · exact hs.comp_pos pos hp }

theorem inTransit_mem [DecidableEq C] {st : CryptoGames.SM.Thm1.Mirror Msg C}
    {Q : Party} {c : C} {r : Record Msg C}
    (h : st.inTransit Q c = some r) : r ∈ st.trans :=
  List.mem_of_find?_eq_some h

end MirrorReach

end MirrorReach

end Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach
