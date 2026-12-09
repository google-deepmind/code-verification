/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperCKA -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma10
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma9
import VCVio.OracleComp.EvalDist.Measure

/-!
# `DeliverForge` Paper-Game Lemma 10 and Theorem 8

**Checked by Lean.** Proves `lemma10_df_paper` and assembles `theorem8_df_paper` under
`corrAllowedPaper`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Construction.DeliverForge.AuthL10DF

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction.AuthL10

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

theorem step_deliverForgeE_DFPaper_le (mo : Mode) (hauth : mo.auth = true)
    (P : Party) (c c' : Header T × E)
    (k : Option (SM.RecvResult M) → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esC : EStateC Γ T Sig SS RS M E I} {sc : CKA.GameState Γ T}
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K}
    (hS : Sync prng Δcka mo esC sc esP sp)
    (ih : ∀ u {esC' sc' esP' sp'},
      Sync prng Δcka mo esC' sc' esP' sp' →
      𝒟[runLDFPaper cka prng fs Δcka qep mo (k u) esC' sc'] {true} ≤
        𝒟[runRDFPaper cka prng fs Δcka qep mo (k u) esP' sp'] {true}) :
    𝒟[stepCDF cka prng fs Δcka qep mo (.inr (.inr (P, c, c'))) esC sc >>= fun r =>
        runLDFPaper cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2] {true} ≤
      𝒟[stepPDF cka prng fs Δcka qep mo (.inr (.inr (P, c, c'))) esP sp >>= fun r =>
        runRDFPaper cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2] {true} :=
  step_deliverForgeE_DF_le_gen cka prng fs Δcka qep mo hauth P c c'
    (fun u => runLDFPaper cka prng fs Δcka qep mo (k u))
    (fun u => runRDFPaper cka prng fs Δcka qep mo (k u)) hS @ih

theorem runLDFPaper_le_runRDFPaper (mo : Mode) (hauth : mo.auth = true)
    (hvalid : SM.lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esC : EStateC Γ T Sig SS RS M E I} {sc : CKA.GameState Γ T}
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K}
    (hS : Sync prng Δcka mo esC sc esP sp) :
    𝒟[runLDFPaper cka prng fs Δcka qep mo oa esC sc] {true} ≤
      𝒟[runRDFPaper cka prng fs Δcka qep mo oa esP sp] {true} := by
  induction oa using OracleComp.inductionOn generalizing esC sc esP sp with
  | pure b' =>
    rw [runLDFPaper_pure, runRDFPaper_pure, hS.authOut_eq]
  | query_bind q k ih =>
    rw [runLDFPaper_query_bind, runRDFPaper_query_bind]
    rcases q with n | (((((⟨P, m_msg, r⟩ | q_ch) | ⟨P, c⟩) | q_inj) | P) | ⟨P, c, c'⟩)
    · exact step_coinsE_le cka prng fs Δcka qep mo n
        (fun u => runLDFPaper cka prng fs Δcka qep mo (k u))
        (fun u => runRDFPaper cka prng fs Δcka qep mo (k u)) hS @ih
    · exact step_transmitE_le cka prng fs Δcka qep mo hvalid P m_msg r
        (fun u => runLDFPaper cka prng fs Δcka qep mo (k u))
        (fun u => runRDFPaper cka prng fs Δcka qep mo (k u))
        (fun rhs hab => runLDFPaper_abort_apply_true_le cka prng fs Δcka qep mo (k none) hab rhs)
        hS @ih
    · exact step_challE_le cka prng fs Δcka qep mo hauth q_ch
        (fun u => runLDFPaper cka prng fs Δcka qep mo (k u))
        (fun u => runRDFPaper cka prng fs Δcka qep mo (k u)) hS @ih
    · exact step_deliverE_le cka prng fs Δcka qep mo hauth P c
        (fun u => runLDFPaper cka prng fs Δcka qep mo (k u))
        (fun u => runRDFPaper cka prng fs Δcka qep mo (k u)) hS @ih
    · exact step_injectE_le cka prng fs Δcka qep mo hauth q_inj
        (fun u => runLDFPaper cka prng fs Δcka qep mo (k u))
        (fun u => runRDFPaper cka prng fs Δcka qep mo (k u))
        (fun rhs hab => runLDFPaper_abort_apply_true_le cka prng fs Δcka qep mo (k none) hab rhs)
        hS @ih
    · exact step_corrE_DFPaper_le cka prng fs Δcka qep mo hauth P k hS @ih
    · exact step_deliverForgeE_DFPaper_le cka prng fs Δcka qep mo hauth P c c' k hS @ih

theorem lemma10_df_paper (_hc : cka.Correct) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthDFPaper cka prng fs lam Δcka qep tL t A)] {true} ≤
      𝒟[PRFPRNG.branch prng false (redPRNGAuthDFPaper cka prng fs lam Δcka qep tL t A)] {true} := by
  by_cases hvg : SM.lastLeakGuessAdmissible (2 + Δcka) tL t = true
  · cases htL : tL with
    | none =>
      subst htL
      have hL : CKA.branch cka Δcka (healEpoch none) true
          (redCKAAuthDFPaper cka prng fs lam Δcka qep none t A) =
          ($ᵗ KC >>= fun kc_ext => $ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
            runLDFPaper cka prng fs Δcka qep ⟨true, none, t⟩ A
              (initES_C cka prng fs lam none kr kc)
              (CKA.initState cka kc_ext true)) := by
        unfold CKA.branch redCKAAuthDFPaper authSimDFPaper engRunDFPaper initCKA runLDFPaper
          initES_C
        simp only [cImpl, Mode.tH, Mode.policy, StateT.run'_eq, StateT.run_lift,
          StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
          simulateQ_sampleT_run, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_apply]
        rfl
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · have hR : PRFPRNG.branch prng false
            (redPRNGAuthDFPaper cka prng fs lam Δcka qep none 0 A) =
            ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
              runRDFPaper cka prng fs Δcka qep ⟨true, none, 0⟩ A
                (initES_P cka prng fs lam (some (prng.up (prng.init kr) lam).1) kr kc)
                (initSP_zero prng kr)) := by
          unfold PRFPRNG.branch redPRNGAuthDFPaper authSimDFPaper engRunDFPaper runRDFPaper initES_P
          simp only [pImpl, Mode.policy, StateT.run'_eq, StateT.run_bind, simulateQ_bind,
            initPRNG_run_none_zero cka prng fs lam, map_eq_bind_pure_comp,
            bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure, Function.comp_apply]
          rfl
        rw [hL, hR]
        have hconst :
            𝒟[$ᵗ KC >>= fun _ : KC => $ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
              runRDFPaper cka prng fs Δcka qep ⟨true, none, 0⟩ A
                (initES_P cka prng fs lam (some (prng.up (prng.init kr) lam).1) kr kc)
                (initSP_zero prng kr)] {true} =
            𝒟[$ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
              runRDFPaper cka prng fs Δcka qep ⟨true, none, 0⟩ A
                (initES_P cka prng fs lam (some (prng.up (prng.init kr) lam).1) kr kc)
                (initSP_zero prng kr)] {true} := by
          rw [OracleComp.evalDist_bind_const]
        rw [← hconst]
        refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
          fun kc_ext _ => ?_
        refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
          fun kr _ => ?_
        refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
          fun kc _ => ?_
        exact runLDFPaper_le_runRDFPaper cka prng fs Δcka qep ⟨true, none, 0⟩ rfl hvg A
          (sync_init_none_zero cka prng fs lam Δcka kr kc kc_ext)
      · have hR : PRFPRNG.branch prng false
            (redPRNGAuthDFPaper cka prng fs lam Δcka qep none t A) =
            ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
              runRDFPaper cka prng fs Δcka qep ⟨true, none, t⟩ A
                (initES_P cka prng fs lam none kr kc)
                (initSP prng lam none kr)) := by
          unfold PRFPRNG.branch redPRNGAuthDFPaper authSimDFPaper engRunDFPaper runRDFPaper initES_P
          simp only [pImpl, Mode.policy, StateT.run'_eq, StateT.run_bind, simulateQ_bind,
            initPRNG_run_none_pos cka prng fs lam t ht, map_eq_bind_pure_comp,
            bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure, Function.comp_apply]
          rfl
        rw [hL, hR]
        have hconst :
            𝒟[$ᵗ KC >>= fun _ : KC => $ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
              runRDFPaper cka prng fs Δcka qep ⟨true, none, t⟩ A
                (initES_P cka prng fs lam none kr kc)
                (initSP prng lam none kr)] {true} =
            𝒟[$ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
              runRDFPaper cka prng fs Δcka qep ⟨true, none, t⟩ A
                (initES_P cka prng fs lam none kr kc)
                (initSP prng lam none kr)] {true} := by
          rw [OracleComp.evalDist_bind_const]
        rw [← hconst]
        refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
          fun kc_ext _ => ?_
        refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
          fun kr _ => ?_
        refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
          fun kc _ => ?_
        exact runLDFPaper_le_runRDFPaper cka prng fs Δcka qep ⟨true, none, t⟩ rfl hvg A
          (sync_init_none_pos cka prng fs lam Δcka t ht kr kc kc_ext)
    | some l =>
      subst htL
      have hL : CKA.branch cka Δcka (healEpoch (some l)) true
          (redCKAAuthDFPaper cka prng fs lam Δcka qep (some l) t A) =
          ($ᵗ KC >>= fun kc => $ᵗ KR >>= fun kr =>
            runLDFPaper cka prng fs Δcka qep ⟨true, some l, t⟩ A
              (initES_C cka prng fs lam (some l) kr kc)
              (CKA.initState cka kc true)) := by
        unfold CKA.branch redCKAAuthDFPaper authSimDFPaper engRunDFPaper initCKA runLDFPaper
          initES_C
        simp only [cImpl, Mode.tH, Mode.policy, StateT.run'_eq, StateT.run_lift,
          StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
          simulateQ_sampleT_run, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_apply]
        rfl
      have hR : PRFPRNG.branch prng false
          (redPRNGAuthDFPaper cka prng fs lam Δcka qep (some l) t A) =
          ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
            runRDFPaper cka prng fs Δcka qep ⟨true, some l, t⟩ A
              (initES_P cka prng fs lam (some (prng.up (prng.init kr) lam).1) kr kc)
              (initSP prng lam (some l) kr)) := by
        unfold PRFPRNG.branch redPRNGAuthDFPaper authSimDFPaper engRunDFPaper runRDFPaper initES_P
        simp only [pImpl, Mode.policy, StateT.run'_eq, StateT.run_bind, simulateQ_bind,
          initPRNG_run_some cka prng fs lam Δcka l t hvg, map_eq_bind_pure_comp,
          bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure, Function.comp_apply]
        rfl
      rw [hL, hR, OracleComp.evalDist_bind_bind_swap ($ᵗ KR) ($ᵗ KC)]
      refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
        fun kc _ => ?_
      refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
        fun kr _ => ?_
      exact runLDFPaper_le_runRDFPaper cka prng fs Δcka qep ⟨true, some l, t⟩ rfl hvg A
        (sync_init_some cka prng fs lam Δcka l t hvg kr kc)
  · have hvg_f : SM.lastLeakGuessAdmissible (2 + Δcka) tL t = false := Bool.eq_false_iff.mpr hvg
    have hred : redCKAAuthDFPaper cka prng fs lam Δcka qep tL t A =
        (engRunDFPaper (hooksCKA cka prng fs Δcka ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
          (Config.auth t) ⟨true, tL, t⟩ (initCKA cka prng fs lam ⟨true, tL, t⟩) {} false A >>=
          fun _ => pure false) := by
      dsimp only [redCKAAuthDFPaper, authSimDFPaper]
      congr 1
      funext r
      cases r with
      | none => rfl
      | some p =>
        exact congrArg pure (authOut_of_validGuess_false (2 + Δcka) ⟨true, tL, t⟩ hvg_f p.2)
    have hbranch : 𝒟[CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthDFPaper cka prng fs lam Δcka qep tL t A)] = 𝒟[(pure false : ProbComp Bool)] := by
      unfold CKA.branch
      rw [hred]
      simp only [StateT.run'_eq, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      refine evalDist_bind_false_of_support ($ᵗ KC) _ fun k _ => ?_
      exact OracleComp.evalDist_bind_const _ _
    rw [hbranch]
    simp

end CryptoGames.SM.Construction.DeliverForge.AuthL10DF

namespace CryptoGames.SM.Construction.DeliverForge

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

theorem lemma9_df_paper (hc : cka.Correct) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    forgeGuessedAdvantagePaper (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme
        tL t A ≤
      𝒟[CKA.branch cka Δcka (healEpoch tL) false
        (redCKAAuthDFPaper cka prng fs lam Δcka qep tL t A)] {true} :=
  AuthL9DF.lemma9_df_paper cka prng fs lam Δcka qep hc tL t A

theorem lemma10_df_paper (hc : cka.Correct) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthDFPaper cka prng fs lam Δcka qep tL t A)] {true} ≤
      𝒟[PRFPRNG.branch prng false (redPRNGAuthDFPaper cka prng fs lam Δcka qep tL t A)] {true} :=
  AuthL10DF.lemma10_df_paper cka prng fs lam Δcka qep hc tL t A

theorem lemma11_df_paper (tL : Option ℕ) (t q : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuthDFPaper cka prng fs lam Δcka qep tL t A)] {true} ≤
      ∑ j ∈ Finset.range q,
        FSAEAD.advantage fs (redFSAuthDFPaper cka prng fs lam Δcka qep j tL t A) :=
  AuthL11.lemma11_df_paper_proof cka prng fs lam Δcka qep tL t q A hq

/-- Theorem 8 for `DeliverForge` under `corrAllowedPaper` at a single guessed pair `(tL, t)`. -/
theorem theorem8_df_paper (hc : cka.Correct) (tL : Option ℕ) (t q : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) :
    forgeGuessedAdvantagePaper (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme
        tL t A ≤
      CKA.advantage cka Δcka (healEpoch tL) (redCKAAuthDFPaper cka prng fs lam Δcka qep tL t A) +
      PRFPRNG.advantage prng (redPRNGAuthDFPaper cka prng fs lam Δcka qep tL t A) +
      ∑ j ∈ Finset.range q,
        FSAEAD.advantage fs (redFSAuthDFPaper cka prng fs lam Δcka qep j tL t A) := by
  rw [CKA.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist]
  set cT := 𝒟[CKA.branch cka Δcka (healEpoch tL) true
    (redCKAAuthDFPaper cka prng fs lam Δcka qep tL t A)]
  set cF := 𝒟[CKA.branch cka Δcka (healEpoch tL) false
    (redCKAAuthDFPaper cka prng fs lam Δcka qep tL t A)]
  set pT := 𝒟[PRFPRNG.branch prng true (redPRNGAuthDFPaper cka prng fs lam Δcka qep tL t A)]
  set pF := 𝒟[PRFPRNG.branch prng false (redPRNGAuthDFPaper cka prng fs lam Δcka qep tL t A)]
  have h9 := lemma9_df_paper cka prng fs lam Δcka qep hc tL t A
  have h10 := lemma10_df_paper cka prng fs lam Δcka qep hc tL t A
  have h11 := lemma11_df_paper cka prng fs lam Δcka qep tL t q A hq
  have hc' : cF {true} ≤ cT {true} + cT.boolDist cF := by
    rw [Measure.boolDist_comm]; exact Measure.apply_true_le_add_boolDist _ _
  have hp' : pF {true} ≤ pT {true} + pT.boolDist pF := by
    rw [Measure.boolDist_comm]; exact Measure.apply_true_le_add_boolDist _ _
  calc forgeGuessedAdvantagePaper (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme
          tL t A
      ≤ cF {true} := h9
    _ ≤ cT {true} + cT.boolDist cF := hc'
    _ ≤ (pT {true} + pT.boolDist pF) + cT.boolDist cF := add_le_add (h10.trans hp') le_rfl
    _ ≤ ((∑ j ∈ Finset.range q, FSAEAD.advantage fs
          (redFSAuthDFPaper cka prng fs lam Δcka qep j tL t A)) + pT.boolDist pF) +
        cT.boolDist cF :=
        add_le_add (add_le_add h11 le_rfl) le_rfl
    _ = _ := by ring

section CoinStrippingPaper

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Thm1 CryptoGames.SM.Thm1L17

variable {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]

end CoinStrippingPaper

end CryptoGames.SM.Construction.DeliverForge
