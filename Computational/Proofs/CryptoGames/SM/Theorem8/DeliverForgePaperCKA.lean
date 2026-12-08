/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeCKA -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePRNG -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma9
import VCVio.OracleComp.EvalDist.Measure

/-!
# `DeliverForgePaper` Lemma 9 and Stage-2 Bucket Game

**Checked by Lean.** Proves Lemma 9 (`lemma9_df_paper`), initial step lemmas of Lemma 10, and the
Stage-2 `(tL, par)` bucket game for `DeliverForge` under `corrAllowedPaper`.-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Construction.DeliverForge.AuthL9DF

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction.AuthL9

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
  (tL : Option ℕ) (tStar : ℕ)

local notation "ASpecDF" =>
  unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

@[expose] def runLDFPaper {α : Type}
    (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)) : ProbComp Bool :=
  ((simulateQ
    (fullImplBaseDFPaper (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme (Config.auth tStar))
    oa).run s) >>= fun res => pure (res.2.win && authLosingConditionsAvoided (2 + Δcka) tL tStar res.2)

@[expose] def runRDFPaper {α : Type}
    (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I))
    (sc : CKA.GameState Γ T) : ProbComp Bool :=
  ((simulateQ
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
      CKA.oracleImpl cka Δcka (healEpoch tL))
    ((simulateQ
      (implEDFPaper (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩)
        (2 + Δcka) qep fs.maxSkip (Config.auth tStar) ⟨true, tL, tStar⟩)
      oa).run es)).run sc) >>= fun res => pure (authOut (2 + Δcka) ⟨true, tL, tStar⟩ res.1.2)

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
  in
theorem runLDFPaper_pure {α : Type} (a : α)
    (s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)) :
    runLDFPaper cka prng fs lam Δcka qep tL tStar (pure a) s =
      pure (s.win && authLosingConditionsAvoided (2 + Δcka) tL tStar s) := by
  simp [runLDFPaper]

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType K] in
theorem runRDFPaper_pure {α : Type} (a : α)
    (es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I))
    (sc : CKA.GameState Γ T) :
    runRDFPaper cka prng fs Δcka qep tL tStar (pure a) es sc =
      pure (authOut (2 + Δcka) ⟨true, tL, tStar⟩ es) := by
  simp [runRDFPaper]

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
  in
theorem runLDFPaper_query_bind {α : Type} (t : (ASpecDF).Domain)
    (k : (ASpecDF).Range t →
      AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)) :
    runLDFPaper cka prng fs lam Δcka qep tL tStar (query (spec := ASpecDF) t >>= k) s =
      (((fullImplBaseDFPaper (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme
        (Config.auth tStar)) t).run s >>=
        fun res => runLDFPaper cka prng fs lam Δcka qep tL tStar (k res.1) res.2) := by
  simp [runLDFPaper, StateT.run_bind]

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType K] in
theorem runRDFPaper_query_bind {α : Type} (t : (ASpecDF).Domain)
    (k : (ASpecDF).Range t →
      AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I))
    (sc : CKA.GameState Γ T) :
    runRDFPaper cka prng fs Δcka qep tL tStar (query (spec := ASpecDF) t >>= k) es sc =
      (((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
          CKA.oracleImpl cka Δcka (healEpoch tL))
        ((implEDFPaper (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩)
          (2 + Δcka) qep fs.maxSkip (Config.auth tStar) ⟨true, tL, tStar⟩ t).run es)).run sc) >>=
        fun res => runRDFPaper cka prng fs Δcka qep tL tStar (k res.1.1) res.1.2 res.2) := by
  simp [runRDFPaper, StateT.run_bind]

omit [Inhabited E] in
theorem doomedAuth_simulateQ_DFPaper {Key St Msg Coins : Type}
    [DecidableEq Msg] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins (Header T × E)) {Δ : ℕ} (hΔ : 0 < Δ)
    {α : Type} (oa : AdversaryCompDF St Msg Coins (Header T × E) α) :
    ∀ {s s' : GameState St Msg (Header T × E)} {a : α},
      DoomedAuth tL tStar s →
      (a, s') ∈ support
        ((simulateQ (fullImplBaseDFPaper sm Δ qep sameHdrScheme (Config.auth tStar)) oa).run s) →
      DoomedAuth tL tStar s' :=
  doomedAuth_simulateQ_DFG qep tL tStar sm hΔ (fun s P => s.corrAllowedPaper P) oa

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K] in
theorem evalDist_runLDFPaper_eq_pure_false_of_doomed
    {α : Type} (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (s : GameState (PartyState Γ T Sig SS RS) M (Header T × E))
    (hdoom : DoomedAuth tL tStar s) :
    𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar oa s] =
      𝒟[(pure false : ProbComp Bool)] :=
  evalDist_runLDFG_eq_pure_false_of_doomed cka prng fs lam Δcka qep tL tStar
    (fun s P => s.corrAllowedPaper P) oa s hdoom

omit [SampleableType CCoins] in
theorem abort_simulateQ_DFPaper {Γv Sv SSv RSv HS : Type} {ι : Type}
    {tspec : OracleSpec.{0, 0} ι} {S : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (tImpl : QueryImpl tspec (StateT S ProbComp))
    {α : Type} (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α) :
    ∀ {es es' : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS} {sc sc' : S} {a : α},
      es.abort = true →
      ((a, es'), sc') ∈ support ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) + tImpl)
        ((simulateQ (implEDFPaper hk Δ qep maxSkip cfg π) oa).run es)).run sc) →
      es'.abort = true :=
  abort_simulateQ_DFG qep hk Δ maxSkip cfg π (fun s P => s.corrAllowedPaper P) tImpl oa

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType K] in
theorem evalDist_runRDFPaper_eq_pure_false_of_abort
    {α : Type} (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I))
    (sc : CKA.GameState Γ T) (hab : es.abort = true) :
    𝒟[runRDFPaper cka prng fs Δcka qep tL tStar oa es sc] =
      𝒟[(pure false : ProbComp Bool)] :=
  evalDist_runRDFG_eq_pure_false_of_abort cka prng fs Δcka qep tL tStar
    (fun s P => s.corrAllowedPaper P) oa es sc hab

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType K] in
theorem step_coins_DFPaper {α : Type} (n : unifSpec.Domain)
    (k : (ASpecDF).Range (Sum.inl n) →
      AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)}
    {sc : CKA.GameState Γ T}
    (hs : Sync9 cka Δcka tL tStar s es sc)
    (ih : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
      𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar (k u) s'] =
        𝒟[runRDFPaper cka prng fs Δcka qep tL tStar (k u) es' sc']) :
    𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar
        (query (spec := ASpecDF) (Sum.inl n) >>= k) s] =
      𝒟[runRDFPaper cka prng fs Δcka qep tL tStar
        (query (spec := ASpecDF) (Sum.inl n) >>= k) es sc] :=
  step_coins_DFG cka prng fs lam Δcka qep tL tStar (fun s P => s.corrAllowedPaper P) n k hs ih

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType K] in
theorem step_chall_DFPaper {α : Type} (P : Party) (m₀ m₁ : M) (r : Option CCoins)
    (k : (ASpecDF).Range
      (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (P, m₀, m₁, r))))))) →
      AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)}
    {sc : CKA.GameState Γ T}
    (hs : Sync9 cka Δcka tL tStar s es sc)
    (ih : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
      𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar (k u) s'] =
        𝒟[runRDFPaper cka prng fs Δcka qep tL tStar (k u) es' sc']) :
    𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar
        (query (spec := ASpecDF)
          (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (P, m₀, m₁, r))))))) >>= k) s] =
      𝒟[runRDFPaper cka prng fs Δcka qep tL tStar
        (query (spec := ASpecDF)
          (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (P, m₀, m₁, r))))))) >>= k)
        es sc] :=
  step_chall_DFG cka prng fs lam Δcka qep tL tStar (fun s P => s.corrAllowedPaper P) P m₀ m₁ r k hs ih

omit [SampleableType KR] [SampleableType K] in
theorem step_corr_DFPaper {α : Type} (P : Party)
    (k : (ASpecDF).Range (Sum.inr (Sum.inl (Sum.inr P))) →
      AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)}
    {sc : CKA.GameState Γ T}
    (hs : Sync9 cka Δcka tL tStar s es sc)
    (ih : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
      𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar (k u) s'] =
        𝒟[runRDFPaper cka prng fs Δcka qep tL tStar (k u) es' sc']) :
    𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar
        (query (spec := ASpecDF) (Sum.inr (Sum.inl (Sum.inr P))) >>= k) s] =
      𝒟[runRDFPaper cka prng fs Δcka qep tL tStar
        (query (spec := ASpecDF) (Sum.inr (Sum.inl (Sum.inr P))) >>= k) es sc] :=
  step_corr_DFG cka prng fs lam Δcka qep tL tStar (fun s P => s.corrAllowedPaper P)
    (fun _ _ _ => rfl) P k hs ih

theorem step_deliver_DFPaper {α : Type} (P : Party) (c : Header T × E)
    (k : (ASpecDF).Range (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (P, c)))))) →
      AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)}
    {sc : CKA.GameState Γ T}
    (hs : Sync9 cka Δcka tL tStar s es sc)
    (ih : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
      𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar (k u) s'] =
        𝒟[runRDFPaper cka prng fs Δcka qep tL tStar (k u) es' sc']) :
    𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar
        (query (spec := ASpecDF) (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (P, c)))))) >>= k)
        s] =
      𝒟[runRDFPaper cka prng fs Δcka qep tL tStar
        (query (spec := ASpecDF) (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (P, c)))))) >>= k)
        es sc] :=
  step_deliver_DFG cka prng fs lam Δcka qep tL tStar (fun s P => s.corrAllowedPaper P) P c k hs ih

theorem step_inject_DFPaper {α : Type} (P : Party) (c : Header T × E)
    (k : (ASpecDF).Range (Sum.inr (Sum.inl (Sum.inl (Sum.inr (P, c))))) →
      AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)}
    {sc : CKA.GameState Γ T}
    (hs : Sync9 cka Δcka tL tStar s es sc)
    (ih : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
      𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar (k u) s'] =
        𝒟[runRDFPaper cka prng fs Δcka qep tL tStar (k u) es' sc']) :
    𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar
        (query (spec := ASpecDF) (Sum.inr (Sum.inl (Sum.inl (Sum.inr (P, c))))) >>= k) s] =
      𝒟[runRDFPaper cka prng fs Δcka qep tL tStar
        (query (spec := ASpecDF) (Sum.inr (Sum.inl (Sum.inl (Sum.inr (P, c))))) >>= k) es sc] :=
  step_inject_DFG cka prng fs lam Δcka qep tL tStar (fun s P => s.corrAllowedPaper P) P c k hs ih

theorem step_transmit_DFPaper {α : Type} (P : Party) (m : M) (r : Option CCoins)
    (k : (ASpecDF).Range
      (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (P, m, r))))))) →
      AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)}
    {sc : CKA.GameState Γ T}
    (hs : Sync9 cka Δcka tL tStar s es sc)
    (ih : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
      𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar (k u) s'] =
        𝒟[runRDFPaper cka prng fs Δcka qep tL tStar (k u) es' sc']) :
    𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar
        (query (spec := ASpecDF)
          (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (P, m, r))))))) >>= k) s] =
      𝒟[runRDFPaper cka prng fs Δcka qep tL tStar
        (query (spec := ASpecDF)
          (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (P, m, r))))))) >>= k)
        es sc] :=
  step_transmit_DFG cka prng fs lam Δcka qep tL tStar (fun s P => s.corrAllowedPaper P) P m r k hs ih

theorem step_deliverForge_DFPaper {α : Type} (P : Party) (c c' : Header T × E)
    (k : (ASpecDF).Range (Sum.inr (Sum.inr (P, c, c'))) →
      AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)}
    {sc : CKA.GameState Γ T}
    (hs : Sync9 cka Δcka tL tStar s es sc)
    (ih : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
      𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar (k u) s'] =
        𝒟[runRDFPaper cka prng fs Δcka qep tL tStar (k u) es' sc']) :
    𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar
        (query (spec := ASpecDF) (Sum.inr (Sum.inr (P, c, c'))) >>= k) s] =
      𝒟[runRDFPaper cka prng fs Δcka qep tL tStar
        (query (spec := ASpecDF) (Sum.inr (Sum.inr (P, c, c'))) >>= k) es sc] :=
  step_deliverForge_DFG cka prng fs lam Δcka qep tL tStar (fun s P => s.corrAllowedPaper P) P c c' k hs ih

theorem runLDFPaper_eq_runRDFPaper_of_sync {α : Type}
    (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)}
    {sc : CKA.GameState Γ T}
    (hs : Sync9 cka Δcka tL tStar s es sc) :
    𝒟[runLDFPaper cka prng fs lam Δcka qep tL tStar oa s] =
      𝒟[runRDFPaper cka prng fs Δcka qep tL tStar oa es sc] :=
  runLDFG_eq_runRDFG_of_sync cka prng fs lam Δcka qep tL tStar (fun s P => s.corrAllowedPaper P)
    (fun _ _ _ => rfl) oa hs

omit [DecidableEq I] [SampleableType I] [SampleableType K] in
theorem forgeGameGuessedPaper_eq_runLDFPaper (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    forgeGameGuessedPaper (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme tL t A =
      ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
        runLDFPaper cka prng fs lam Δcka qep tL t A
          (initState (scheme cka prng fs lam) (kr, kc) false)) := by
  unfold forgeGameGuessedPaper runBaseDFPaper runLDFPaper
  simp only [uniformSample, SampleableType.selectElem, seq_eq_bind_map, map_eq_bind_pure_comp,
    Function.comp_apply, pure_bind, bind_assoc]

/-- Bounds `forgeGuessedAdvantagePaper` at `(tL, t)` by the real-world CKA branch of
`redCKAAuthDFPaper`. -/
theorem lemma9_df_paper (hc : cka.Correct) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    forgeGuessedAdvantagePaper (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme tL t A ≤
      𝒟[CKA.branch cka Δcka (healEpoch tL) false
        (redCKAAuthDFPaper cka prng fs lam Δcka qep tL t A)] {true} := by
  by_cases hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true
  · apply le_of_eq
    unfold forgeGuessedAdvantagePaper
    rw [forgeGameGuessedPaper_eq_runLDFPaper]
    congr 1
    cases htL : tL with
    | none =>
      subst htL
      unfold CKA.branch redCKAAuthDFPaper authSimDFPaper engRunDFPaper initCKA
      simp only [StateT.run'_eq, StateT.run_bind, StateT.run_lift, StateT.run_pure,
        pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, simulateQ_sampleT_run,
        map_bind]
      symm
      refine (evalDist_bind_congr ($ᵗ KC) _
        (fun _ => $ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
          runLDFPaper cka prng fs lam Δcka qep none t A
            (initState (scheme cka prng fs lam) (kr, kc) false)) ?_).trans ?_
      · intro kc_ext
        refine evalDist_bind_congr _ _ _ fun kr => ?_
        refine evalDist_bind_congr _ _ _ fun kc => ?_
        symm
        refine (runLDFPaper_eq_runRDFPaper_of_sync cka prng fs lam Δcka qep none t A
          (sync9_init_none cka prng fs lam Δcka t hc hvg kr kc kc_ext)).trans ?_
        simp only [runRDFPaper, bind_pure_comp, map_pure]
        rfl
      · exact OracleComp.evalDist_bind_const ($ᵗ KC) _
    | some l =>
      subst htL
      unfold CKA.branch redCKAAuthDFPaper authSimDFPaper engRunDFPaper initCKA
      simp only [StateT.run'_eq, StateT.run_bind, StateT.run_lift, StateT.run_pure,
        pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, simulateQ_sampleT_run,
        map_bind]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ KR) ($ᵗ KC)]
      refine evalDist_bind_congr _ _ _ fun kc => ?_
      refine evalDist_bind_congr _ _ _ fun kr => ?_
      refine (runLDFPaper_eq_runRDFPaper_of_sync cka prng fs lam Δcka qep (some l) t A
        (Sync9.sync9_init prng fs lam hc hvg kr kc)).trans ?_
      simp only [runRDFPaper, bind_pure_comp, map_pure]
      rfl
  · have hvg_f : lastLeakGuessAdmissible (2 + Δcka) tL t = false := Bool.eq_false_iff.mpr hvg
    have hzero :
        forgeGuessedAdvantagePaper (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme tL t A =
          0 := by
      unfold forgeGuessedAdvantagePaper forgeGameGuessedPaper
      simp only []
      refine evalDist_true_eq_zero_of_support _ _ fun res _ => ?_
      simp [authLosingConditionsAvoided, hvg_f]
    rw [hzero]
    exact zero_le

end CryptoGames.SM.Construction.DeliverForge.AuthL9DF

namespace CryptoGames.SM.Construction.DeliverForge.AuthL10DF

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction.AuthL10

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

@[expose] def stepCDFPaper (mo : Mode)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esC : EStateC Γ T Sig SS RS M E I) (sc : CKA.GameState Γ T) :
    ProbComp (((SMSpecDF Γ T Sig SS RS M CCoins E).Range q ×
      EStateC Γ T Sig SS RS M E I) × CKA.GameState Γ T) :=
  (simulateQ (cImpl cka Δcka mo.tH)
    ((implEDFPaper (hooksCKA cka prng fs Δcka mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run
      esC)).run sc

@[expose] def stepPDFPaper (mo : Mode)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) :
    ProbComp (((SMSpecDF Γ T Sig SS RS M CCoins E).Range q ×
      EStateP Γ T Sig SS RS M E K) × PRFPRNG.GameState Sig I K) :=
  (simulateQ (pImpl prng)
    ((implEDFPaper (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run
      esP)).run sp

@[expose] def runLDFPaper (mo : Mode) (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esC : EStateC Γ T Sig SS RS M E I) (sc : CKA.GameState Γ T) : ProbComp Bool := do
  let r ← (simulateQ (cImpl cka Δcka mo.tH)
    ((simulateQ
      (implEDFPaper (hooksCKA cka prng fs Δcka mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
      oa).run esC)).run sc
  pure (authOut (2 + Δcka) mo.policy r.1.2)

@[expose] def runRDFPaper (mo : Mode) (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) : ProbComp Bool := do
  let r ← (simulateQ (pImpl prng)
    ((simulateQ
      (implEDFPaper (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
      oa).run esP)).run sp
  pure (authOut (2 + Δcka) mo.policy r.1.2)

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType K] in
theorem runLDFPaper_pure (mo : Mode) (b' : Bool) (esC : EStateC Γ T Sig SS RS M E I)
    (sc : CKA.GameState Γ T) :
    runLDFPaper cka prng fs Δcka qep mo (pure b') esC sc =
      pure (authOut (2 + Δcka) mo.policy esC) := by
  simp [runLDFPaper, map_eq_bind_pure_comp]

omit [SampleableType KR] [SampleableType KC] in
theorem runRDFPaper_pure (mo : Mode) (b' : Bool) (esP : EStateP Γ T Sig SS RS M E K)
    (sp : PRFPRNG.GameState Sig I K) :
    runRDFPaper cka prng fs Δcka qep mo (pure b') esP sp =
      pure (authOut (2 + Δcka) mo.policy esP) := by
  simp [runRDFPaper, map_eq_bind_pure_comp]

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType K] in
theorem runLDFPaper_query_bind (mo : Mode)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (k : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esC : EStateC Γ T Sig SS RS M E I) (sc : CKA.GameState Γ T) :
    runLDFPaper cka prng fs Δcka qep mo (liftM (OracleSpec.query q) >>= k) esC sc =
      stepCDFPaper cka prng fs Δcka qep mo q esC sc >>= fun r =>
        runLDFPaper cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2 := by
  simp [runLDFPaper, stepCDFPaper, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp,
    bind_assoc]

omit [SampleableType KR] [SampleableType KC] in
theorem runRDFPaper_query_bind (mo : Mode)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (k : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) :
    runRDFPaper cka prng fs Δcka qep mo (liftM (OracleSpec.query q) >>= k) esP sp =
      stepPDFPaper cka prng fs Δcka qep mo q esP sp >>= fun r =>
        runRDFPaper cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2 := by
  simp [runRDFPaper, stepPDFPaper, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp,
    bind_assoc]

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType K] in
@[simp]
theorem stepCDFPaper_coins (mo : Mode) (n : unifSpec.Domain)
    (esC : EStateC Γ T Sig SS RS M E I) (sc : CKA.GameState Γ T) :
    stepCDFPaper cka prng fs Δcka qep mo (.inl n) esC sc =
      stepC cka prng fs Δcka qep mo (.inl n) esC sc := rfl

omit [SampleableType KR] [SampleableType KC] in
@[simp]
theorem stepPDFPaper_coins (mo : Mode) (n : unifSpec.Domain)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) :
    stepPDFPaper cka prng fs Δcka qep mo (.inl n) esP sp =
      stepP cka prng fs Δcka qep mo (.inl n) esP sp := rfl

omit [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType K] in
@[simp]
theorem stepCDFPaper_deliverForge (mo : Mode)
    (df : Party × (Header T × E) × (Header T × E))
    (esC : EStateC Γ T Sig SS RS M E I) (sc : CKA.GameState Γ T) :
    stepCDFPaper cka prng fs Δcka qep mo (.inr (.inr df)) esC sc =
      stepCDF cka prng fs Δcka qep mo (.inr (.inr df)) esC sc := rfl

omit [SampleableType KR] [SampleableType KC] in
@[simp]
theorem stepPDFPaper_deliverForge (mo : Mode)
    (df : Party × (Header T × E) × (Header T × E))
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) :
    stepPDFPaper cka prng fs Δcka qep mo (.inr (.inr df)) esP sp =
      stepPDF cka prng fs Δcka qep mo (.inr (.inr df)) esP sp := rfl

theorem stepCDFPaper_abort (mo : Mode)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esC : EStateC Γ T Sig SS RS M E I) (sc : CKA.GameState Γ T) (hab : esC.abort = true) :
    ∀ r ∈ support (stepCDFPaper cka prng fs Δcka qep mo q esC sc), r.1.2.abort = true := by
  intro r hr
  rcases q with n | ((q14 | P) | ⟨P, c, c'⟩)
  · exact stepC_abort cka prng fs Δcka qep mo (.inl n) esC sc hab r hr
  · exact stepC_abort cka prng fs Δcka qep mo (.inr (.inl q14)) esC sc hab r hr
  · simp only [stepCDFPaper, implEDFPaper, QueryImpl.add_apply, corrEPaper, StateT.run_bind,
      StateT.run_get, pure_bind, hab, Bool.true_or, ↓reduceIte, StateT.run_pure, simulateQ_pure,
      support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hab
  · exact stepCDF_abort cka prng fs Δcka qep mo (.inr (.inr (P, c, c'))) esC sc hab r hr

theorem runLDFPaper_abort (mo : Mode) (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esC : EStateC Γ T Sig SS RS M E I} {sc : CKA.GameState Γ T} (hab : esC.abort = true) :
    𝒟[runLDFPaper cka prng fs Δcka qep mo oa esC sc] = 𝒟[(pure false : ProbComp Bool)] := by
  induction oa using OracleComp.inductionOn generalizing esC sc with
  | pure b' =>
    rw [runLDFPaper_pure]
    simp [authOut, hab]
  | query_bind q k ih =>
    rw [runLDFPaper_query_bind]
    exact evalDist_bind_false_of_support _ _ fun r hr =>
      ih r.1.1 (stepCDFPaper_abort cka prng fs Δcka qep mo q esC sc hab r hr)

theorem runLDFPaper_abort_apply_true_le (mo : Mode) (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esC : EStateC Γ T Sig SS RS M E I} {sc : CKA.GameState Γ T} (hab : esC.abort = true)
    (rhs : ℝ≥0∞) :
    𝒟[runLDFPaper cka prng fs Δcka qep mo oa esC sc] {true} ≤ rhs := by
  rw [runLDFPaper_abort cka prng fs Δcka qep mo oa hab]
  simp

theorem step_coinsE_DFPaper_le (mo : Mode) (n : unifSpec.Domain)
    (k : (SMSpec Γ T Sig SS RS M CCoins E).Range (.inl n) → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esC : EStateC Γ T Sig SS RS M E I} {sc : CKA.GameState Γ T}
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K}
    (hS : Sync prng Δcka mo esC sc esP sp)
    (ih : ∀ u {esC' sc' esP' sp'}, Sync prng Δcka mo esC' sc' esP' sp' →
      𝒟[runLDFPaper cka prng fs Δcka qep mo (k u) esC' sc'] {true} ≤
        𝒟[runRDFPaper cka prng fs Δcka qep mo (k u) esP' sp'] {true}) :
    𝒟[stepC cka prng fs Δcka qep mo (.inl n) esC sc >>= fun r =>
        runLDFPaper cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2] {true} ≤
      𝒟[stepP cka prng fs Δcka qep mo (.inl n) esP sp >>= fun r =>
        runRDFPaper cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2] {true} := by
  rw [stepC_coinsE, stepP_coinsE, bind_map_left, bind_map_left]
  exact OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
    fun u _ => ih u hS

theorem step_challE_DFPaper_le (mo : Mode) (hauth : mo.auth = true)
    (q : Party × M × M × Option CCoins)
    (k : Option (Header T × E) → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esC : EStateC Γ T Sig SS RS M E I} {sc : CKA.GameState Γ T}
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K}
    (hS : Sync prng Δcka mo esC sc esP sp)
    (ih : ∀ u {esC' sc' esP' sp'}, Sync prng Δcka mo esC' sc' esP' sp' →
      𝒟[runLDFPaper cka prng fs Δcka qep mo (k u) esC' sc'] {true} ≤
        𝒟[runRDFPaper cka prng fs Δcka qep mo (k u) esP' sp'] {true}) :
    𝒟[stepC cka prng fs Δcka qep mo (.inr (.inl (.inl (.inl (.inr q))))) esC sc >>= fun r =>
        runLDFPaper cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2] {true} ≤
      𝒟[stepP cka prng fs Δcka qep mo (.inr (.inl (.inl (.inl (.inr q))))) esP sp >>= fun r =>
        runRDFPaper cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2] {true} := by
  rw [stepC_challE cka prng fs Δcka qep mo hauth, stepP_challE cka prng fs Δcka qep mo hauth,
    pure_bind, pure_bind]
  exact ih none hS

theorem step_corrE_DFPaper_le (mo : Mode) (hauth : mo.auth = true) (P : Party)
    (k : Option (PartyState Γ T Sig SS RS) → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esC : EStateC Γ T Sig SS RS M E I} {sc : CKA.GameState Γ T}
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K}
    (hS : Sync prng Δcka mo esC sc esP sp)
    (ih : ∀ u {esC' sc' esP' sp'}, Sync prng Δcka mo esC' sc' esP' sp' →
      𝒟[runLDFPaper cka prng fs Δcka qep mo (k u) esC' sc'] {true} ≤
        𝒟[runRDFPaper cka prng fs Δcka qep mo (k u) esP' sp'] {true}) :
    𝒟[stepCDFPaper cka prng fs Δcka qep mo (.inr (.inl (.inr P))) esC sc >>= fun r =>
        runLDFPaper cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2] {true} ≤
      𝒟[stepPDFPaper cka prng fs Δcka qep mo (.inr (.inl (.inr P))) esP sp >>= fun r =>
        runRDFPaper cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2] {true} := by
  have hwin : esP.g.win = esC.g.win := eraseSt_win hS.g_eq
  have hca : esP.g.corrAllowedPaper P = esC.g.corrAllowedPaper P :=
    AuthL11.eraseSt_corrAllowedPaper hS.g_eq P
  by_cases hguard : esC.g.win || !esC.g.corrAllowedPaper P
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hguard
    have hC :
        stepCDFPaper cka prng fs Δcka qep mo (.inr (.inl (.inr P))) esC sc =
          pure ((none, esC), sc) := by
      simp [stepCDFPaper, implEDFPaper, corrEPaper, hS.abort_C, hguard, StateT.run_pure]
    have hP :
        stepPDFPaper cka prng fs Δcka qep mo (.inr (.inl (.inr P))) esP sp =
          pure ((none, esP), sp) := by
      simp [stepPDFPaper, implEDFPaper, corrEPaper, hS.abort_P, hwin, hca, hguard, StateT.run_pure]
    rw [hC, hP, pure_bind, pure_bind]
    exact ih none hS
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hguard
    have hld : mo.policy.leakDoom esP.g (esP.g.afterCorr P) =
        mo.policy.leakDoom esC.g (esC.g.afterCorr P) :=
      eraseSt_leakDoom hS.g_eq (eraseSt_afterCorr hS.g_eq P) mo.policy
    have hcd : mo.policy.corrDoom esP.g P = mo.policy.corrDoom esC.g P :=
      eraseSt_corrDoom hS.g_eq mo.policy P
    by_cases hdoom : mo.policy.leakDoom esC.g (esC.g.afterCorr P) || mo.policy.corrDoom esC.g P
    · simp only [Bool.or_eq_true] at hdoom
      have hC : stepCDFPaper cka prng fs Δcka qep mo (.inr (.inl (.inr P))) esC sc =
          pure ((none, { esC with abort := true }), sc) := by
        simp [stepCDFPaper, implEDFPaper, corrEPaper, abortE, hS.abort_C, hguard, hdoom,
          StateT.run_modify]
      rw [hC, pure_bind]
      exact runLDFPaper_abort_apply_true_le cka prng fs Δcka qep mo (k none) rfl _
    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hdoom
      have hkr : knownRoot mo (esC.g.epoch P) = true :=
        knownRoot_of_not_doom mo hauth esC.g P hdoom.1 hdoom.2
      have hrootP : (esP.g.st P).root = some (esC.g.st P).root := by
        rw [hS.root_P P, hkr]
        rfl
      have hP : stepPDFPaper cka prng fs Δcka qep mo (.inr (.inl (.inr P))) esP sp =
          pure ((some (realParty (esC.g.st P) (esP.g.st P).γ (esC.g.st P).root
            (esC.g.st P).vS (esC.g.st P).vR), { esP with g := esP.g.afterCorr P }), sp) := by
        simp [stepPDFPaper, implEDFPaper, corrEPaper, hooksPRNG, hS.abort_P, hwin, hca, hguard,
          hld, hcd, hdoom.1, hdoom.2, hrootP, StateT.run_modify, hS.realParty_eq P]
      by_cases hloc : localCKA mo Δcka (esC.g.epoch P)
      · have hγC : (esC.g.st P).γ = some (esP.g.st P).γ := by
          rw [hS.γ_C P, hloc]
          rfl
        have hC : stepCDFPaper cka prng fs Δcka qep mo (.inr (.inl (.inr P))) esC sc =
            pure ((some (realParty (esC.g.st P) (esP.g.st P).γ (esC.g.st P).root
              (esC.g.st P).vS (esC.g.st P).vR), { esC with g := esC.g.afterCorr P }), sc) := by
          simp [stepCDFPaper, implEDFPaper, corrEPaper, hooksCKA, hS.abort_C, hguard, hdoom.1,
            hdoom.2, hγC, StateT.run_modify]
        rw [hC, hP, pure_bind, pure_bind]
        exact ih _ (hS.afterCorr P)
      · simp only [Bool.not_eq_true] at hloc
        have hγC : (esC.g.st P).γ = none := by
          rw [hS.γ_C P, hloc]
          rfl
        have hcka := (hS.cka_st P (Or.inl hloc)).1
        by_cases hcorr : sc.allowCorr mo.tH || sc.finished Δcka mo.tH P
        · simp only [Bool.or_eq_true] at hcorr
          have hC : stepCDFPaper cka prng fs Δcka qep mo (.inr (.inl (.inr P))) esC sc =
              pure ((some (realParty (esC.g.st P) (esP.g.st P).γ (esC.g.st P).root
                (esC.g.st P).vS (esC.g.st P).vR), { esC with g := esC.g.afterCorr P }), sc) := by
            simp [stepCDFPaper, implEDFPaper, corrEPaper, hooksCKA, liftC, CKA.corrQuery, cImpl,
              CKA.oracleImpl, CKA.corrImpl, hS.abort_C, hguard, hdoom.1, hdoom.2, hγC,
              hcorr, hcka, simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp,
              StateT.run_modify]
          rw [hC, hP, pure_bind, pure_bind]
          exact ih _ (hS.afterCorr P)
        · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hcorr
          have hC : stepCDFPaper cka prng fs Δcka qep mo (.inr (.inl (.inr P))) esC sc =
              pure ((none, { esC with abort := true }), sc) := by
            simp [stepCDFPaper, implEDFPaper, corrEPaper, abortE, hooksCKA, liftC, CKA.corrQuery,
              cImpl, CKA.oracleImpl, CKA.corrImpl, hS.abort_C, hguard, hdoom.1, hdoom.2, hγC,
              hcorr, simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp,
              StateT.run_modify]
          rw [hC, pure_bind]
          exact runLDFPaper_abort_apply_true_le cka prng fs Δcka qep mo (k none) rfl _

end CryptoGames.SM.Construction.DeliverForge.AuthL10DF

/-! ## Stage-2 bucket game under `corrAllowedPaper` -/

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM CryptoGames.SM.Engine

section BucketGamePaper

variable {Key St Msg Coins : Type} {T E : Type} [DecidableEq Msg] [DecidableEq T] [DecidableEq E]

@[expose] def fullImplBaseDFPaperBucket (sm : SMScheme Key St Msg Coins (Header T × E)) (Δcka qep : ℕ)
    [SampleableType Coins] (sameHdr : (Header T × E) → (Header T × E) → Bool)
    (tL : Option ℕ) (par : Bool) :
    QueryImpl (unifSpec + specDF St Msg Coins (Header T × E))
      (StateT (GameState St Msg (Header T × E) × Option ℕ) ProbComp) :=
  withWinEpDF (fun c => c.1.1) GameState.win
    (fullImplBaseDFPaper sm (2 + Δcka) qep sameHdr (bucketAuthCfg Δcka tL par))

/-- Single-win Stage-2 `(tL, par)` bucket authenticity game under `corrAllowedPaper`. -/
@[expose] def forgeGameBucketPaper (sm : SMScheme Key St Msg Coins (Header T × E)) (Δcka qep : ℕ)
    [SampleableType Key] [SampleableType Coins]
    (sameHdr : (Header T × E) → (Header T × E) → Bool) (tL : Option ℕ) (par : Bool)
    (B : AdversaryDF St Msg Coins (Header T × E)) : ProbComp Bool := do
  let k ← $ᵗ Key
  let (_, (s, winEp)) ←
    (simulateQ (fullImplBaseDFPaperBucket sm Δcka qep sameHdr tL par) B).run
      (initState sm k false, none)
  return match winEp with
    | none => false
    | some tWin => s.win && authLosingConditionsAvoided (2 + Δcka) tL tWin s

@[expose] noncomputable def forgeBucketAdvantagePaper (sm : SMScheme Key St Msg Coins (Header T × E))
    (Δcka qep : ℕ) [SampleableType Key] [SampleableType Coins]
    (sameHdr : (Header T × E) → (Header T × E) → Bool) (tL : Option ℕ) (par : Bool)
    (B : AdversaryDF St Msg Coins (Header T × E)) : ℝ≥0∞ :=
  𝒟[forgeGameBucketPaper sm Δcka qep sameHdr tL par B] {true}

end BucketGamePaper

section BucketEnginePaper

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]

/-- Bucket engine `corr` oracle under `corrAllowedPaper` (no target-specific doom check). -/
@[expose] def corrEPaperBucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) :
    QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun P => do
  let es ← get
  if es.abort || es.g.win || !(es.g.corrAllowedPaper P) then return none
  let s₁ := es.g.afterCorr P
  match ← liftH (hk.reveal es.g P (es.g.st P)) with
  | none =>
    abortE
    return none
  | some st =>
    modify fun es => { es with g := s₁ }
    return some st

/-- Underlying 6-oracle `DeliverForgePaper` bucket engine implementation on `EState` (before
`withWinEpDF`). -/
@[expose] def implEDFPaperBucketRaw {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) :
    QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  let i₁ : QueryImpl ((Party × M × Option CCoins) →ₒ Option (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) := transmitEBucket hk Δ qep
  let i₂ : QueryImpl ((Party × M × M × Option CCoins) →ₒ Option (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) := challEBucket
  let i₃ : QueryImpl ((Party × (Header T × E)) →ₒ Option (RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := deliverE hk maxSkip cfg
  let i₄ : QueryImpl ((Party × (Header T × E)) →ₒ Option (RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := injectE hk Δ qep cfg
  let i₅ : QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS))
      (EM tspec Γv T Sv SSv RSv M E HS) := corrEPaperBucket hk
  let iSpec : QueryImpl (spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd i₁ i₂) i₃) i₄) i₅
  let iDf : QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    deliverForgeE hk Δ qep cfg
  HAdd.hAdd i₀ (HAdd.hAdd iSpec iDf)

/-- Extended 6-oracle `DeliverForgePaper` bucket engine implementation on `EState × Option ℕ`. -/
@[expose] def implEDFPaperBucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) :
    QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (StateT (EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × Option ℕ) (TComp tspec)) :=
  withWinEpDF (fun c => c.1.1) (fun es => es.g.win) (implEDFPaperBucketRaw hk Δ qep maxSkip cfg)

/-- Run an extended `AdversaryDF` in the paper bucket engine (`implEDFPaperBucket`). -/
@[expose] def engRunDFPaperBucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS)
    (b : Bool) (A : AdversaryDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) :
    TComp tspec (Option (Bool × (EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × Option ℕ))) := do
  let (vs, h) ← init.run h₀
  match vs with
  | none => return none
  | some (vA, vB) =>
    let g : Ctx Γv T Sv SSv RSv M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := b }
    let res ←
      (simulateQ (implEDFPaperBucket hk Δ qep maxSkip cfg) A).run ({ g := g, h := h }, none)
    return some res

/-- Paper bucket authenticity outcome: `authOutBucket Δ tL st`. -/
@[expose] def authOutBucketPaper {VPt Msg C HS : Type} [DecidableEq Msg] [DecidableEq C]
    (Δ : ℕ) (tL : Option ℕ) (st : EState VPt Msg C HS × Option ℕ) : Bool :=
  authOutBucket Δ tL st

/-- Stage-2 `(tL, par)` bucket CKA authenticity reduction `B_cka_u` under `corrAllowedPaper`. -/
@[expose] def redCKAAuthDFPaperBucket (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    CKA.Adversary Γ CCoins T I :=
  show CKA.AdversaryComp Γ CCoins T I Bool from do
  let r ← engRunDFPaperBucket (hooksCKABucket cka prng fs Δcka tL par)
    (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
    (initCKA cka prng fs lam ⟨true, tL, 0⟩) {} false A
  return match r with
    | none => false
    | some (_, st) => authOutBucketPaper (2 + Δcka) tL st

theorem lemma9_df_paper_bucket [DecidableEq I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (hc : cka.Correct) (hΔ : 0 < Δcka) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    forgeBucketAdvantagePaper (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par A ≤
      𝒟[CKA.branch cka Δcka (healEpoch tL) false
        (redCKAAuthDFPaperBucket cka prng fs lam Δcka qep tL par A)] {true} :=
  lemma9_df_bucket_gen cka prng fs lam Δcka qep hc hΔ tL par
    (fun s P => s.corrAllowedPaper P) (fun _ _ _ => rfl) A

/-- Stage-2 `(tL, par)` bucket CKA hop (`lemma9_df_paper_bucket` + CKA triangle inequality):
bounds `forgeBucketAdvantagePaper` by a single `CKA.advantage` at `healEpoch tL` plus the ideal CKA
world (`b = true`) of `redCKAAuthDFPaperBucket` (ready to telescope across `B_prng_u` and hoist MAC
once per `(tL, par)` bucket). -/
theorem forgeBucketAdvantagePaper_le_cka_add_branch_true [DecidableEq I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (hc : cka.Correct) (hΔ : 0 < Δcka) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    forgeBucketAdvantagePaper (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par A ≤
      CKA.advantage cka Δcka (healEpoch tL)
        (redCKAAuthDFPaperBucket cka prng fs lam Δcka qep tL par A) +
      𝒟[CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthDFPaperBucket cka prng fs lam Δcka qep tL par A)] {true} := by
  refine (lemma9_df_paper_bucket cka prng fs lam Δcka qep hc hΔ tL par A).trans ?_
  rw [CKA.advantage_eq_boolDist, add_comm, Measure.boolDist_comm]
  exact Measure.apply_true_le_add_boolDist _ _

/-- Non-paper Stage-2 `(tL, par)` bucket CKA hop (`lemma9_df_bucket` + CKA triangle inequality). -/
theorem forgeBucketAdvantage_le_cka_add_branch_true [DecidableEq I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (hc : cka.Correct) (hΔ : 0 < Δcka) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    forgeBucketAdvantage (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par A ≤
      CKA.advantage cka Δcka (healEpoch tL)
        (redCKAAuthDFBucket cka prng fs lam Δcka qep tL par A) +
      𝒟[CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthDFBucket cka prng fs lam Δcka qep tL par A)] {true} := by
  refine (lemma9_df_bucket cka prng fs lam Δcka qep hc hΔ tL par A).trans ?_
  rw [CKA.advantage_eq_boolDist, add_comm, Measure.boolDist_comm]
  exact Measure.apply_true_le_add_boolDist _ _

end BucketEnginePaper

end CryptoGames.SM.Construction.DeliverForge
