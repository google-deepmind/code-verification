/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS3
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedPRNG3
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma9

/-!
# Paper-Engine Healing-Epoch Boundary and Shifted Reductions

Reductions and Lemma 9 for the boundary cell of the paper `DeliverForge` engine at `Δ = 2`,
the Theorem 8 bounds for the shifted paper games, and `NoBadCoinsDF` for `challSimDF'Paper`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory OracleComp OracleSpec

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction
open CryptoGames.LibsignalSM.Proofs.Refinement

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι}
  {HS KC Γ CCoins T I KR Sig K SS RS M E Γv Sv SSv RSv : Type}

section AuthL9ShiftedDir2PaperEnd

open CryptoGames.SM.Construction.AuthL9
open CryptoGames.SM.Construction.DeliverForge.AuthL9DF
open CryptoGames.SM.Construction.AuthL9DFDir2

variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

private def DoomedAuthShiftedDir2Paper {St Msg C : Type} (l : ℕ) (s : GameState St Msg C) : Prop :=
  Doomed1 (some (l - 1)) (l + 1) s ∨ Doomed2 (l + 1) s ∨
    Doomed3 (some (l - 1)) (l + 1) s ∨ (Party.senderOf (l + 1), l + 1) ∈ s.corrs ∨
    (s.win = true ∧ l - 1 ∉ s.leaks)

private theorem doomedAuthShiftedDir2Paper_not_win {St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (l : ℕ) (s : GameState St Msg C) (hd : DoomedAuthShiftedDir2Paper l s) :
    (s.win && authOKDir2 (some (l - 1)) (l + 1) s) = false := by
  rcases hd with h1 | h2 | h3 | hk4 | ⟨_, hnl⟩
  · unfold authOKDir2
    rw [← Bool.and_assoc, doomedAuth_not_win 2 (some (l - 1)) (l + 1) s (Or.inl h1), Bool.false_and]
  · unfold authOKDir2
    rw [← Bool.and_assoc, doomedAuth_not_win 2 (some (l - 1)) (l + 1) s (Or.inr (Or.inl h2)), Bool.false_and]
  · unfold authOKDir2
    rw [← Bool.and_assoc, doomedAuth_not_win 2 (some (l - 1)) (l + 1) s (Or.inr (Or.inr (Or.inl h3))), Bool.false_and]
  · simp [authOKDir2, hk4]
  · have hcan : (canon (l + 1) s == some (l - 1)) = false := by
      rw [beq_eq_false_iff_ne]; intro hc; exact hnl (List.mem_filter.mp (list_max?_mem hc)).1
    simp [authOKDir2, authLosingConditionsAvoided, hcan]

private theorem doomedAuthShiftedDir2Paper_epMgmt {St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    {qep l : ℕ} {s s₁ : GameState St Msg C} {P : Party} {bad : Bool}
    (hw : s.win = false) (hd : DoomedAuthShiftedDir2Paper l s) (hep : s.epMgmt 2 qep P bad = some s₁) :
    DoomedAuthShiftedDir2Paper l s₁ := by
  unfold GameState.epMgmt at hep
  split_ifs at hep with hs hq1 hb hq2
  · injection hep with hep; subst hep
    rcases hd with h1 | ⟨hw2, ⟨m, hm, htm⟩, htr⟩ | h3 | hk4 | ⟨hw5, _⟩
    · exact Or.inl (doomed1_of_leaks_sub h1 fun x hx => by simp [GameState.leak, List.mem_cons, hx])
    · exact Or.inr (Or.inl ⟨hw2, ⟨maxOpt s.tL (s.epoch P + 1), rfl, le_trans htm (le_maxOpt_left hm _)⟩, htr⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hk4)))
    · rw [hw] at hw5; nomatch hw5
  · injection hep with hep; subst hep
    rcases hd with h1 | h2 | h3 | hk4 | ⟨hw5, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hk4)))
    · rw [hw] at hw5; nomatch hw5
  · injection hep with hep; subst hep; exact hd

private theorem doomedAuthShiftedDir2Paper_record {St Msg C : Type} {l : ℕ}
    {s : GameState St Msg C} (P : Party) (st' : St) (r : Record Msg C) (isChall : Bool)
    (hr : r.pos.epoch = s.epoch P) (hd : DoomedAuthShiftedDir2Paper l s) :
    DoomedAuthShiftedDir2Paper l (s.record 2 P st' r isChall) := by
  rcases hd with h1 | ⟨hw2, ⟨m, hm, htm⟩, htr⟩ | h3 | hk4 | h5
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨hw2, ⟨m, hm, htm⟩, fun r' hr' heq => ?_⟩)
    simp only [GameState.record, List.mem_cons] at hr' ⊢
    rcases hr' with rfl | hr'
    · have hsafe : s.safeCh 2 P = false := by
        simp only [GameState.safeCh, healedBy, hm, ← hr, heq, decide_eq_false_iff_not]; omega
      simp [hsafe]
    · have hmem := htr r' hr' heq; split_ifs <;> simp [hmem]
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hk4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

private theorem doomedAuthShiftedDir2Paper_accept {St Msg C : Type} {l : ℕ}
    {s : GameState St Msg C} (P : Party) (st' : St) (pos : Pos)
    (hd : DoomedAuthShiftedDir2Paper l s) :
    DoomedAuthShiftedDir2Paper l (s.accept P st' pos) := by
  rcases hd with h1 | ⟨hw2, ⟨m, hm, htm⟩, htr⟩ | h3 | hk4 | h5
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨hw2, ⟨m, hm, htm⟩, fun r hr heq => ?_⟩)
    simp only [GameState.accept, GameState.delete, List.mem_filter] at hr ⊢
    exact ⟨htr r hr.1 heq, hr.2⟩
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hk4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

private theorem doomedAuthShiftedDir2Paper_afterCorrShifted {St Msg C : Type}
    [DecidableEq Msg] [DecidableEq C] {l : ℕ}
    {s : GameState St Msg C} (P : Party) (hw : s.win = false) (hd : DoomedAuthShiftedDir2Paper l s) :
    DoomedAuthShiftedDir2Paper l (afterCorrShifted l s P) := by
  rcases hd with h1 | ⟨hw2, ⟨m, hm, htm⟩, htr⟩ | h3 | hk4 | ⟨hw5, _⟩
  · exact Or.inl (doomed1_of_leaks_sub h1 fun x hx => by
      simp [afterCorrShifted, GameState.leak, List.mem_cons, hx])
  · refine Or.inr (Or.inl ⟨hw2, ⟨_, rfl, le_trans htm (le_maxOpt_left hm _)⟩, fun r hr heq => ?_⟩)
    simp only [afterCorrShifted, GameState.leak, List.mem_append] at hr ⊢
    exact Or.inr (htr r hr heq)
  · exact Or.inr (Or.inr (Or.inl (doomed3_of_corrs_sub h3 fun x hx => by
      simp [afterCorrShifted, List.mem_cons, hx])))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [afterCorrShifted, List.mem_cons, hk4]))))
  · rw [hw] at hw5; nomatch hw5

private theorem doomedAuthShiftedDir2Paper_win_of_not_triv {St Msg C : Type}
    [DecidableEq Msg] [DecidableEq C] {l : ℕ}
    {s : GameState St Msg C} {Q : Party} {t' i' : ℕ}
    (htr : trivB1 (l + 1) s ⟨Q.other, t', i'⟩ = false)
    (hfull : (Config.auth (Msg := Msg) (l + 1)).injectFull t' = true)
    (hd : DoomedAuthShiftedDir2Paper l s) :
    DoomedAuthShiftedDir2Paper l { s with win := true } := by
  simp only [Config.auth, beq_iff_eq] at hfull
  rcases hd with h1 | h2 | h3 | hk4 | ⟨_, hnl⟩
  · exact Or.inl h1
  · exact False.elim (by
      rw [trivB1_of_trivial (doomed2_trivial_tStar (by omega) h2 ⟨Q.other, t', i'⟩ hfull)] at htr; cases htr)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hk4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hnl⟩)))

private theorem doomedAuthShiftedDir2Paper_simulateQ_DF {Key St Msg Coins : Type}
    [DecidableEq Msg] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins (Header T × E)) (l qep : ℕ)
    {α : Type} (oa : AdversaryCompDF St Msg Coins (Header T × E) α) :
    ∀ {s s' : GameState St Msg (Header T × E)} {a : α},
      DoomedAuthShiftedDir2Paper l s →
      (a, s') ∈ support
        ((simulateQ
          (fullImplBaseDFShiftedDir2Paper sm l qep (l + 1) sameHdrScheme (Config.auth (l + 1)))
          oa).run s) →
      DoomedAuthShiftedDir2Paper l s' :=
  doomed_simulateQ_DF_gen
    (oracleImplShiftedDir2Paper sm l qep (l + 1) (Config.auth (l + 1)))
    (deliverForgeBaseImplB1 sm qep (l + 1) sameHdrScheme (Config.auth (l + 1)))
    (DoomedAuthShiftedDir2Paper l)
    (fun t => doomed_oracleImplShifted_gen sm 2 l qep (l + 1)
      (injectImplB1 sm qep (l + 1) (Config.auth (l + 1))) (DoomedAuthShiftedDir2Paper l)
      (fun hw hd hep hr => doomedAuthShiftedDir2Paper_record _ _ _ false hr
        (doomedAuthShiftedDir2Paper_epMgmt hw hd hep))
      (fun hd => doomedAuthShiftedDir2Paper_accept _ _ _ hd)
      (fun {Q c s s' u} hd hmem => by
        dsimp only [injectImplB1] at hmem; rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
        split_ifs at hmem with hcond
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
          rw [hmem.2]; exact hd
        · cases hrcv : sm.receive (s.st Q) c with
          | none =>
            simp only [hrcv, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
            rw [hmem.2]; exact hd
          | some res =>
            rcases res with ⟨st', t', i', m'⟩; rw [hrcv] at hmem; dsimp only at hmem
            exact doomed_recv_accept_or_win_gen (doomedAuthShiftedDir2Paper_accept Q st' ⟨Q.other, t', i'⟩)
              (doomedAuthShiftedDir2Paper_win_of_not_triv) hd hmem)
      (fun hw hd => doomedAuthShiftedDir2Paper_afterCorrShifted _ hw hd) t)
    (fun ⟨P, c, c'⟩ {s s' u} hd hmem => by
      dsimp only [deliverForgeBaseImplB1] at hmem; rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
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
              exact doomed_recv_accept_or_win_gen (doomedAuthShiftedDir2Paper_accept P st' ⟨P.other, t', i'⟩)
                (doomedAuthShiftedDir2Paper_win_of_not_triv) hd hmem) oa

private structure Sync9ShiftedDir2 (cka : CKAScheme KC Γ CCoins T I) (l : ℕ)
    (s : GameState (PartyState Γ T Sig SS RS) M (Header T × E))
    (esS : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I))
    (sc : CKA.GameState Γ T) : Prop where
  hl : 1 ≤ l
  base : Sync9Dir2 cka (l - 1) s { g := esS.g, h := esS.h.base, abort := esS.abort } sc
  γPre_eq : ∀ P, esS.g.epoch P + 1 ≤ l → esS.h.γPre P = some (s.st P).γ

private theorem Sync9ShiftedDir2.toSync9Shifted {cka : CKAScheme KC Γ CCoins T I} {l : ℕ}
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {esS : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I)}
    {sc : CKA.GameState Γ T} (hs : Sync9ShiftedDir2 cka l s esS sc) :
    Sync9Shifted cka l ((l - 1) + 3) s esS sc :=
  ⟨hs.hl, hs.base.base, hs.γPre_eq⟩

private theorem evalDist_runLDir2_true_eq_zero_of_doomed
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l : ℕ)
    {α : Type} (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (s : GameState (PartyState Γ T Sig SS RS) M (Header T × E))
    (hdoom : DoomedAuthShiftedDir2Paper l s) :
    𝒟[runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) 2 l qep (l + 1) (trivB1 (l + 1)))
        (fun s => s.win && authOKDir2 (some (l - 1)) (l + 1) s) oa s] {true} = 0 := by
  unfold runLDFShiftedGen
  rw [← fullImplBaseDFShiftedDir2Paper_eq_gen]
  apply AuthL9.evalDist_true_eq_zero_of_support
  rintro ⟨a, s'⟩ hmem
  exact doomedAuthShiftedDir2Paper_not_win l s'
    (doomedAuthShiftedDir2Paper_simulateQ_DF (scheme cka prng fs lam) l qep oa hdoom hmem)

/-- Shifted-paper Lemma 9 at `Δ = 2`: `forgeGuessedAdvantageShiftedDir2Paper` at `(l, l + 1)`
(`1 ≤ l`) is bounded by the real-world CKA branch (`b = false`) of `redCKAAuthDFShiftedDir2Paper`
at `t_CKA = l + 1` and `Δcka = 1`. -/
theorem lemma9_df_shifted_dir2_paper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l : ℕ)
    (hc : cka.Correct) (hl : 1 ≤ l)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hnbc : AuthL9DFDir2.NoBadCoinsDF A) :
    forgeGuessedAdvantageShiftedDir2Paper (scheme cka prng fs lam) qep sameHdrScheme l (l + 1) A ≤
      𝒟[CKA.branch cka 1 (l + 1) false
        (redCKAAuthDFShiftedDir2Paper cka prng fs lam qep l (l + 1) A)] {true} := by
  have hfg : forgeGameGuessedShiftedDir2Paper (scheme cka prng fs lam) qep sameHdrScheme l (l + 1) A =
      ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
        runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) 2 l qep (l + 1) (trivB1 (l + 1)))
          (fun s => s.win && authOKDir2 (some (l - 1)) (l + 1) s) A
          (initState (scheme cka prng fs lam) (kr, kc) false)) := by
    unfold forgeGameGuessedShiftedDir2Paper runBaseDFShiftedDir2Paper runLDFShiftedGen
    rw [fullImplBaseDFShiftedDir2Paper_eq_gen]
    simp only [uniformSample, SampleableType.selectElem, seq_eq_bind_map, map_eq_bind_pure_comp,
      Function.comp_apply, pure_bind, bind_assoc]
  have hred : redCKAAuthDFShiftedDir2Paper cka prng fs lam qep l (l + 1) A =
      (show CKA.AdversaryComp Γ CCoins T I Bool from do
        match ← (do
          let (vpOpt, h₁) ← (initCKAShifted cka prng fs lam l).run {}
          match vpOpt with
          | none => return none
          | some (vpA, vpB) =>
            let g₀ : GameState (VP (Option Γ) T Sig SS RS) M (Header T × E) :=
              { st := fun | .A => vpA | .B => vpB, b := false }
            let res ← (simulateQ (implEDFShiftedGen cka prng fs 2 l qep (l + 1) 0 (trivB1 (l + 1))) A).run { g := g₀, h := h₁, abort := false }
            return some res) with
        | none => return false
        | some (_, es) => return authOut 2 ⟨true, some (l - 1), l + 1⟩ es) := by
    unfold redCKAAuthDFShiftedDir2Paper authSimDFShiftedDir2Paper engRunDFShiftedDir2Paper
    dsimp only; rw [implEDFShiftedDir2Paper_eq_gen]
    congr 1
    · congr 1; funext ⟨vpOpt, h₁⟩; rcases vpOpt with _ | ⟨vpA, vpB⟩ <;> rfl
    · funext r; rcases r with _ | ⟨_, es⟩ <;> rfl
  unfold forgeGuessedAdvantageShiftedDir2Paper; rw [hfg, hred]
  refine lemma9_df_shifted_init_core cka prng fs lam l hl _ _ _ _ A fun kr kc => ?_
  refine runLDFShiftedGen_le_runRDFShiftedGen cka prng fs lam 2 l qep (l + 1) 0 ((l - 1) + 3)
    (trivB1 (l + 1)) (trivB1 (l + 1))
    (fun s => s.win && authOKDir2 (some (l - 1)) (l + 1) s)
    (authOut 2 ⟨true, some (l - 1), l + 1⟩) (Sync9ShiftedDir2 cka l)
    (fun hs => hs.toSync9Shifted)
    (fun {s es sc} hs ho => by
      have hab : es.abort = false := hs.base.base.no_abort
      have hwin : s.win = es.g.win := by rw [hs.base.base.s_eq]; rfl
      have hok : authLosingConditionsAvoided 2 (some (l - 1)) (l + 1) s =
          authLosingConditionsAvoided 2 (some (l - 1)) (l + 1) es.g := by rw [hs.base.base.s_eq]; rfl
      dsimp only [authOut, authOKDir2] at ho ⊢
      rw [hab, ← hwin, ← hok]
      simp only [Bool.and_eq_true, Bool.not_false, true_and] at ho ⊢
      exact ⟨ho.1, ho.2.1⟩)
    (fun hs pos => by rw [hs.base.base.s_eq]; rfl)
    (fun {s es sc} hs P i' hsafe => by
      rw [trivB1_eq_trivial_of_new_epoch (l + 1) es.g P ⟨P.other, es.g.epoch P + 1, i'⟩ rfl]
      exact trivial_false_of_safeInj_dir2 hs.base (P := P) hsafe (by dsimp; omega))
    (fun hs => ⟨hs.hl, hs.base.sync9_win true, hs.γPre_eq⟩)
    (fun hs P vR' pos hpos => ⟨hs.hl, hs.base.sync9_accept_same (P := P) vR' (pos := pos) hpos,
      (sync9Shifted_accept_same hs.toSync9Shifted (P := P) vR' (pos := pos) hpos).γPre_eq⟩)
    (fun {s es sc} hs P σ' vR' pos ht heq hns T_t hagr => ⟨hs.hl, by
      have hbase_eq :
          (if pos.epoch + 1 ≤ l then
              { es.h with γPre := Function.update es.h.γPre P (some (cka.receive (s.st P).γ T_t).1) }
           else es.h).base = es.h.base := by split_ifs <;> rfl
      dsimp only; rw [hbase_eq]; exact hs.base.sync9_accept_new (P := P) σ' vR' (pos := pos) ht heq hns T_t hagr,
      (sync9Shifted_accept_new hs.toSync9Shifted (P := P) σ' vR' (pos := pos) ht heq hns T_t hagr).γPre_eq⟩)
    (fun hs P m hw => AuthL9DFDir2.transmitImpl_run_eq_dir2 cka prng fs lam qep hs.base hw)
    (fun {s es sc} hs P m coins s₁ hw hep hld oa' => by
      obtain ⟨hwin1, htr1, _, htL1, htL2⟩ := hs.base.epMgmt_tL_inv hep
      let out := send cka prng fs (s.st P) m coins
      have hdoom : DoomedAuthShiftedDir2Paper l
          ((AuthL9.realGS sc s₁).record 2 P out.1
            ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false) := by
        rcases doomed12_of_leakDoom_epMgmt_core (Δ := 2) (P := P) (by omega) (hw ▸ hwin1) htr1 htL1 htL2
          (fun r' hr' => ⟨(hs.base.base.trans_inv r' hr').2.1, (hs.base.base.trans_inv r' hr').2.2.1⟩)
          hld out.1 m out.2 false with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      dsimp only
      exact evalDist_runLDir2_true_eq_zero_of_doomed cka prng fs lam qep l oa' _ hdoom)
    (fun {s es sc} hs P hns vS' m e =>
      ⟨hs.hl, hs.base.sync9_send_same (P := P) hns vS' m e false, fun Q hQ => by
        by_cases hQP : Q = P
        · subst Q; simpa [GameState.record, Function.update] using hs.γPre_eq P hQ
        · simpa [GameState.record, Function.update_of_ne hQP] using hs.γPre_eq Q hQ⟩)
    (fun {s es sc} hs P s₁ hsend hep coins m => by
      have hq : ¬qep < es.g.epoch P + 1 := by intro hq; simp [GameState.epMgmt, hsend, hq] at hep
      have hs₁_epoch : s₁.epoch = Function.update es.g.epoch P (es.g.epoch P + 1) := by
        unfold GameState.epMgmt at hep; simp only [hsend, hq, ↓reduceIte] at hep
        split_ifs at hep <;> (injection hep with hep; subst hep; rfl)
      have hs₁_st : s₁.st = es.g.st := by
        unfold GameState.epMgmt at hep; simp only [hsend, hq, ↓reduceIte] at hep
        split_ifs at hep <;> (injection hep with hep; subst hep; rfl)
      refine ⟨hs.hl, hs.base.sync9_send_new prng fs hsend hep coins m false, fun Q hQ => ?_⟩
      simp only [GameState.record, hs₁_epoch] at hQ ⊢
      by_cases hQP : Q = P
      · subst Q; simp only [Function.update_self] at hQ; simp [hQ, Function.update]
      · simp only [Function.update_of_ne hQP] at hQ
        simp only [Function.update_of_ne hQP, hs.base.base.s_eq, AuthL9.realGS, hs₁_st]
        split_ifs <;> simpa [Function.update_of_ne hQP, hs.base.base.s_eq, AuthL9.realGS] using hs.γPre_eq Q hQ)
    (fun {s es sc} hs P => by
      refine ⟨hs.hl, ⟨(sync9Shifted_corr hs.toSync9Shifted P).baseSync, fun pos hpos => ?_⟩, hs.γPre_eq⟩
      simp only [afterCorrShifted, GameState.leak, List.mem_append, List.mem_map, List.mem_filter] at hpos
      have he_ge : max (es.g.epoch .A) (es.g.epoch .B) ≤
          (if max (es.g.epoch .A) (es.g.epoch .B) = l ∧ es.g.epoch P + 1 ≤ l
           then l - 1 else max (es.g.epoch .A) (es.g.epoch .B)) + 1 := by split_ifs <;> omega
      rcases hpos with ⟨r, ⟨hr, _⟩, rfl⟩ | hpos
      · have hinv := (hs.base.base.trans_inv r hr).2.2.1; dsimp only at hinv
        have hmax : es.g.epoch r.pos.sender ≤ max (es.g.epoch .A) (es.g.epoch .B) := by cases r.pos.sender <;> simp
        cases hstL : es.g.tL <;>
          simp only [afterCorrShifted, GameState.leak, hstL, maxOpt, healedBy, decide_eq_false_iff_not] <;> omega
      · have hun := hs.base.comp_unhealed2 pos hpos; dsimp only at hun
        cases hstL : es.g.tL with
        | none => simp [hstL, healedBy] at hun
        | some m₀ =>
          simp only [hstL, healedBy, decide_eq_false_iff_not] at hun
          simp only [afterCorrShifted, GameState.leak, hstL, maxOpt, healedBy, decide_eq_false_iff_not]; omega)
    (fun {s es sc} hs P hw hd oa' => by
      have hdoom : DoomedAuthShiftedDir2Paper l (afterCorrShifted l s P) := by
        rcases doomed123_of_corr_doom_core hs.base.base.s_eq hw hs.base.base.tL_none hs.base.base.tL_some
          (fun r' hr' => ⟨(hs.base.base.trans_inv r' hr').2.1, (hs.base.base.trans_inv r' hr').2.2.1⟩) hd with
          h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
      exact evalDist_runLDir2_true_eq_zero_of_doomed cka prng fs lam qep l oa' _ hdoom)
    (fun {s es sc} hs P oa' _ hld hcd hloc => by
      by_cases hk4 : P = Party.senderOf (l + 1) ∧ es.g.epoch P = l + 1
      · right
        have hdoom : DoomedAuthShiftedDir2Paper l (afterCorrShifted l s P) := by
          refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          rw [hs.base.base.s_eq]; rcases hk4 with ⟨rfl, hk4_ep⟩; simp [afterCorrShifted, AuthL9.realGS, hk4_ep]
        exact evalDist_runLDir2_true_eq_zero_of_doomed cka prng fs lam qep l oa' _ hdoom
      · left; by_contra hnot
        have hhl := hs.hl
        have hloc' : es.g.epoch P < (l - 1) + 2 + 1 := by simpa [AuthL9.isLocal] using hloc
        rw [afterCorrShifted_eq_afterCorr_of_not l es.g P (fun ⟨_, h⟩ => hnot h)] at hld
        have hP_ne_rcv : P ≠ Party.receiverOf (l + 1) := by
          intro hrcv; unfold Policy.corrDoom at hcd; rw [← hrcv] at hcd
          have hlt : l - 1 < es.g.epoch P := by omega
          simp [ltOpt, hlt] at hcd
        have hP_snd : P = Party.senderOf (l + 1) := by
          cases P <;> cases h : Party.senderOf (l + 1) <;> simp [Party.receiverOf, Party.other, h] at hP_ne_rcv ⊢
        have hepP : es.g.epoch P = l := by have hne : es.g.epoch P ≠ l + 1 := fun heq => hk4 ⟨hP_snd, heq⟩; omega
        have hle_other : es.g.epoch P.other ≤ es.g.epoch P + 1 := by
          have h := hs.base.base.epoch_le P.other; dsimp only at h; rwa [Party.other_other] at h
        have hne_other : es.g.epoch P.other ≠ l + 1 := by
          intro heq_o
          have hsnd_o : P.other.sendsIn (l + 1) = true := by
            rw [← heq_o]; apply hs.base.base.epoch_step_sends P.other; rw [Party.other_other, hepP, heq_o]
          exact Party.other_ne P ((AuthL9.eq_senderOf_of_sendsIn hsnd_o).trans hP_snd.symm)
        have hmax_eq : max (es.g.epoch .A) (es.g.epoch .B) = l := by
          cases P <;> simp [Party.other] at hepP hle_other hne_other ⊢ <;> omega
        have hm'_eq : maxOpt es.g.tL (max (es.g.epoch .A) (es.g.epoch .B)) = l := by
          rw [hmax_eq]
          cases hstL : es.g.tL with
          | none => simp [maxOpt]
          | some m₀ =>
            have hm₀ := hs.base.base.leaks_ub m₀ (hs.base.base.tL_some m₀ hstL).1; dsimp only at hm₀
            simp only [maxOpt]; omega
        unfold Policy.leakDoom at hld; simp only [Bool.or_eq_false_iff, List.any_eq_false] at hld
        have h1 := hld.1 (maxOpt es.g.tL (max (es.g.epoch .A) (es.g.epoch .B)))
          (by simp [GameState.afterCorr, GameState.leak])
        rw [hm'_eq] at h1
        have hlt1 : l - 1 < l := by omega
        have hlt2 : l < l + 1 := by omega
        simp [ltOpt, hlt1, hlt2] at h1)
    (fun {s es sc} hs P c Tn k _ hsafe hnsend hstep hc2 hhon htriv_f ih => by
      have htriv_eq : ∀ pos, trivB1 (l + 1) s pos = trivB1 (l + 1) es.g pos := fun pos => by rw [hs.base.base.s_eq]; rfl
      have hrcvR := AuthL9.vRecv_new_dishonest_ne cka prng fs 1 (some (l - 1)) 0 (rec := none)
        hs.base.base hnsend hstep hc2 hhon (by omega)
      dsimp only at hrcvR; rw [StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]
      simp only [pure_bind, StateT.run_pure, simulateQ_pure]
      cases hrcvL : receive cka prng fs (s.st P) c with
      | none => simp [ih (some .rejected) hs]
      | some res =>
        rcases res with ⟨st', t', i', m'⟩
        have ht' : t' = c.1.1 := AuthL9.receive_t_eq cka prng fs hrcvL; subst ht'
        simp only [htriv_eq, htriv_f, Bool.false_eq_true, ↓reduceIte]
        by_cases hqep : qep + 1 < c.1.1
        · simp [hqep, ih (some .rejected) hs]
        · simp only [hqep, ↓reduceIte]
          by_cases hfull : (c.1.1 == l + 1) = true
          · have heq_l1 : es.g.epoch P + 1 = l + 1 := by have h := beq_iff_eq.mp hfull; omega
            have hdoom : DoomedAuthShiftedDir2Paper l { s with win := true } := by
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))
              dsimp only; rw [hs.base.base.s_eq]; dsimp only [AuthL9.realGS]; intro hl'
              cases hstL : es.g.tL with
              | none => rw [hs.base.base.tL_none hstL] at hl'; nomatch hl'
              | some m =>
                have hle := (hs.base.base.tL_some m hstL).2 (l - 1) hl'
                unfold GameState.safeInj at hsafe; simp only [hstL, healedBy, decide_eq_true_eq] at hsafe
                have hmin : min (es.g.epoch .A) (es.g.epoch .B) ≤ es.g.epoch P := by cases P <;> simp
                omega
            simp only [hfull, ↓reduceIte, pure_bind]
            rw [evalDist_runLDir2_true_eq_zero_of_doomed cka prng fs lam qep l _ _ hdoom]
            exact zero_le
          · simp [hfull, ih (some .rejected) hs])
    hnbc ⟨hl, Sync9Dir2.sync9_init prng fs lam hc kr kc, fun P _ => by cases P <;> rfl⟩

end AuthL9ShiftedDir2PaperEnd

private theorem adv_le_cka_prng_fs {adv fsSum : ℝ≥0∞} {cT cF pT pF : Measure Bool}
    (h9 : adv ≤ cF {true}) (h10 : cT {true} ≤ pF {true}) (h11 : pT {true} ≤ fsSum) :
    adv ≤ cT.boolDist cF + pT.boolDist pF + fsSum := by
  have hc' : cF {true} ≤ cT {true} + cT.boolDist cF := by
    rw [Measure.boolDist_comm]; exact Measure.apply_true_le_add_boolDist _ _
  have hp' : pF {true} ≤ pT {true} + pT.boolDist pF := by
    rw [Measure.boolDist_comm]; exact Measure.apply_true_le_add_boolDist _ _
  calc adv ≤ cF {true} := h9
    _ ≤ cT {true} + cT.boolDist cF := hc'
    _ ≤ (pT {true} + pT.boolDist pF) + cT.boolDist cF := add_le_add (h10.trans hp') le_rfl
    _ ≤ (fsSum + pT.boolDist pF) + cT.boolDist cF := add_le_add (add_le_add h11 le_rfl) le_rfl
    _ = _ := by ring

/-- Theorem-8 instance for the `Δ = 2` shifted paper game at `l = t - 1`. -/
theorem forgeGuessedAdvantageShiftedDir2Paper_le_reds
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep t q : ℕ)
    (hc : cka.Correct) (ht2 : 2 ≤ t)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hnbc : AuthL9DFDir2.NoBadCoinsDF A) (hq : DeliverForge.MakesAtMostQueriesDF A q) :
    forgeGuessedAdvantageShiftedDir2Paper (scheme cka prng fs lam) qep
        DeliverForge.sameHdrScheme (t - 1) t A ≤
      CKA.advantage cka 1 (healEpoch (some (t - 2)))
        (redCKAAuthDFShiftedDir2Paper cka prng fs lam qep (t - 1) t A) +
      PRFPRNG.advantage prng
        (redPRNGAuthDFShiftedDir2Paper cka prng fs lam qep (t - 1) t A) +
      ∑ j ∈ Finset.range q,
        FSAEAD.advantage fs
          (redFSAuthDFShiftedDir2Paper cka prng fs lam qep j (t - 1) t A) := by
  rw [CKA.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist]
  have hl1 : 1 ≤ t - 1 := by omega
  have ht_eq : (t - 1) + 1 = t := by omega
  have hheal : healEpoch (some (t - 2)) = (t - 1) + 1 := by simp only [healEpoch]; omega
  refine adv_le_cka_prng_fs ?_ ?_ (lemma11_df_shifted_dir2_paper cka prng fs lam qep (t - 1) t q A hq)
  · rw [hheal, ← ht_eq]; exact lemma9_df_shifted_dir2_paper cka prng fs lam qep (t - 1) hc hl1 A hnbc
  · rw [hheal]; exact lemma10_df_shifted_dir2_paper cka prng fs lam qep (t - 1) t hl1 A

/-- Theorem-8 instance for the `Δ = 2 + 1` shifted paper game at `l = t - 2`. -/
theorem forgeGuessedAdvantageShiftedPaper_le_reds
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep t q : ℕ)
    (hc : cka.Correct) (ht3 : 3 ≤ t)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hnbc : AuthL9DFDir2.NoBadCoinsDF A)
    (hq : DeliverForge.MakesAtMostQueriesDF A q) :
    forgeGuessedAdvantageShiftedPaper (scheme cka prng fs lam) (2 + 1) qep
        DeliverForge.sameHdrScheme (t - 2) t A ≤
      CKA.advantage cka 1 (healEpoch (some (t - 3)))
        (redCKAAuthDFShiftedPaper cka prng fs lam 1 qep (t - 2) t A) +
      PRFPRNG.advantage prng
        (redPRNGAuthDFShiftedPaper cka prng fs lam 1 qep (t - 2) t A) +
      ∑ j ∈ Finset.range q,
        FSAEAD.advantage fs
          (redFSAuthDFShiftedPaper cka prng fs lam 1 qep j (t - 2) t A) := by
  rw [CKA.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist]
  have hl1 : 1 ≤ t - 2 := by omega
  have hheal : healEpoch (some (t - 3)) = (t - 2) + 1 := by simp only [healEpoch]; omega
  refine adv_le_cka_prng_fs ?_ ?_ (lemma11_df_shifted_paper cka prng fs lam 1 qep (t - 2) t q A hq)
  · rw [hheal]; exact lemma9_df_shifted_paper cka prng fs lam qep (t - 2) t hc hl1 A hnbc
  · rw [hheal]; exact lemma10_df_shifted_paper cka prng fs lam 1 qep (t - 2) t hl1 A

section NoBadCoinsSimDFPrimePaper

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Thm1 CryptoGames.SM.Thm1L17

variable {St Msg Coins C : Type}

local notation "CompDF" => AdversaryCompDF St Msg Coins C
local notation "RedMDF" => StateT (Mirror Msg C) (AdversaryCompDF St Msg Coins C)

private lemma nbc_lift {q : (unifSpec + specDF St Msg Coins C).Domain}
    (hq : ∀ P m r, q = Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (P, m, r)))))) → r = none)
    (s : Mirror Msg C) :
    AuthL9DFDir2.NoBadCoinsDF ((StateT.lift (query (spec := unifSpec + specDF St Msg Coins C) q : CompDF _) : RedMDF _).run s) :=
  AuthL9DFDir2.NoBadCoinsDF.query_bind q (fun a => pure (a, s)) hq fun a => .pure (a, s)

private lemma nbc_simOraclesDF'Paper [DecidableEq C] (Δ qep : ℕ)
    (o : (specDF St Msg Coins C).Domain) (s : Mirror Msg C) :
    AuthL9DFDir2.NoBadCoinsDF ((simOraclesDF'Paper (St := St) (Coins := Coins) Δ qep o).run s) := by
  rcases o with (((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · unfold simOraclesDF'Paper simTransmitDF'Paper transmitQueryDF
    simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind]
    refine (nbc_lift (fun _ _ _ hq => by cases hq; rfl) s).bind fun ⟨res, s₃⟩ => ?_
    rcases res with _ | c
    · exact .pure _
    · cases s.epMgmt Δ qep P false <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] <;> exact .pure _
  · unfold simOraclesDF'Paper simChallDF'Paper transmitQueryDF
    simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.epMgmt Δ qep P false with
    | none => exact .pure _
    | some s₁ =>
      dsimp only; split
      · exact .pure _
      · refine (nbc_lift (fun _ _ _ hq => by cases hq; rfl) s).bind fun ⟨res, s₃⟩ => ?_
        cases res <;> exact .pure _
  · unfold simOraclesDF'Paper simDeliverDF deliverQueryDF
    simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind]
    refine (nbc_lift (fun _ _ _ hq => by cases hq) s).bind fun ⟨res, s₃⟩ => ?_
    rcases res with _ | (_ | ⟨t', i', m⟩)
    · exact .pure _
    · exact .pure _
    · cases s.inTransit P.other c <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] <;> exact .pure _
  · unfold simOraclesDF'Paper simInjectDF injectQueryDF
    simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind]
    refine (nbc_lift (fun _ _ _ hq => by cases hq) s).bind fun ⟨res, s₃⟩ => ?_
    rcases res with _ | (_ | ⟨t', i', m⟩) <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] <;> exact .pure _
  · unfold simOraclesDF'Paper simCorrDFPaper corrQueryDF
    simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind]
    split
    · exact .pure _
    · refine (nbc_lift (fun _ _ _ hq => by cases hq) s).bind fun ⟨res, s₃⟩ => ?_
      dsimp only; split_ifs <;> (try simp only [StateT.bind, StateT.set, StateT.pure, pure_bind]) <;> exact .pure _
  · unfold simOraclesDF'Paper simDeliverForgeDF deliverForgeQuery
    simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind]
    refine (nbc_lift (fun _ _ _ hq => by cases hq) s).bind fun ⟨res, s₃⟩ => ?_
    rcases res with _ | (_ | ⟨t', i', m⟩) <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] <;> exact .pure _

theorem noBadCoinsDF_simulateQ_simImplDF'Paper_run [DecidableEq C] (Δ qep : ℕ) {α : Type}
    (oa : AdversaryCompDF St Msg Coins C α) (m : Mirror Msg C) :
    AuthL9DFDir2.NoBadCoinsDF ((simulateQ (simImplDF'Paper Δ qep) oa).run m) := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure a => rw [simulateQ_pure]; exact .pure _
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    refine AuthL9DFDir2.NoBadCoinsDF.bind ?_ fun p => ih p.1 p.2
    rcases t with n | o
    · unfold simImplDF'Paper; simp only [QueryImpl.add_apply]
      exact nbc_lift (fun _ _ _ hq => by cases hq) m
    · exact nbc_simOraclesDF'Paper Δ qep o m

/-- `challSimDF'Paper Δ qep A` always satisfies `AuthL9DFDir2.NoBadCoinsDF`. -/
theorem noBadCoinsDF_challSimDF'Paper [DecidableEq C] (Δ qep : ℕ)
    (A : AdversaryDF St Msg Coins C) :
    AuthL9DFDir2.NoBadCoinsDF (challSimDF'Paper Δ qep A) := by
  have hlift : ∀ {α} (oa : ProbComp α), AuthL9DFDir2.NoBadCoinsDF (liftM oa : CompDF α) := fun oa => by
    induction oa using OracleComp.inductionOn with
    | pure a => exact .pure a
    | query_bind t r ih =>
      exact .query_bind (.inl t) (fun u => liftM (r u)) (fun _ _ _ hq => nomatch hq) ih
  refine (hlift ($ᵗ Bool)).bind fun b => ?_
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  exact (noBadCoinsDF_simulateQ_simImplDF'Paper_run Δ qep A { st := fun _ => (), b }).bind fun p => .pure p.1

end NoBadCoinsSimDFPrimePaper

end CryptoGames.SM.Construction.DeliverForge
