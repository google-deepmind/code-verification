/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeFS -- proof-setup: allow-public-import

/-!
# Lemma 11 for `DeliverForgePaper` (Hop H2 → FS-AEAD)

**Checked by Lean.** Proves `lemma11_df_paper_proof`, bounding `redPRNGAuthDFPaper` under
`corrAllowedPaper` by the sum of FS-AEAD advantages of `redFSAuthDFPaper j` over `j < q`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Construction.AuthL11

open CryptoGames.SM.Construction
open CryptoGames.SM.Construction.DeliverForge
open Engine
open SM

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ) (mo : Mode)

omit [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K] in
theorem eraseSt_corrAllowedPaper {St₁ St₂ : Type} {s₁ : GameState St₁ M (Header T × E)}
    {s₂ : GameState St₂ M (Header T × E)} (h : eraseSt s₁ = eraseSt s₂) (P : Party) :
    s₁.corrAllowedPaper P = s₂.corrAllowedPaper P := by
  unfold GameState.corrAllowedPaper
  rw [show s₁.chall = s₂.chall from congrArg GameState.chall h]

def stepPDFPaper (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) :
    ProbComp (((SMSpecDF Γ T Sig SS RS M CCoins E).Range q × EStateP Γ T Sig SS RS M E K) ×
      PRFPRNG.GameState Sig I K) :=
  (simulateQ (pImpl prng)
    ((implEDFPaper (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run
      esP)).run sp

def stepLDFPaper (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    ProbComp ((SMSpecDF Γ T Sig SS RS M CCoins E).Range q × EStateL Γ T Sig SS RS M E K I) :=
  simulateQ lImpl
    ((implEDFPaper (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run
      esL)

@[expose] def runPDFPaper (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) : ProbComp Bool := do
  let r ← (simulateQ (pImpl prng)
    ((simulateQ (implEDFPaper (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
      oa).run esP)).run sp
  pure (authOut (2 + Δcka) mo.policy r.1.2)

@[expose] def runLocDFPaper (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) : ProbComp Bool := do
  let r ← simulateQ lImpl
    ((simulateQ (implEDFPaper (hooksLocal cka prng fs mo)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esL)
  pure (authOut (2 + Δcka) mo.policy r.2)

@[expose] def runLocAtDFPaper (j : ℕ) (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) : ProbComp Bool := do
  let r ← simulateQ lImpl
    ((simulateQ (implEDFPaper (hooksLocal cka prng fs mo)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esL)
  pure (authOut (2 + Δcka) mo.policy r.2 && (r.2.h.lastIdx == some j))

@[expose] def localAuthDFPaper (tL : Option ℕ) (t : ℕ) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocal cka prng fs lam mo).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLocDFPaper cka prng fs Δcka qep mo A { g, h }

@[expose] def localAuthAtDFPaper (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocal cka prng fs lam mo).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLocAtDFPaper cka prng fs Δcka qep mo j A { g, h }

def stepLFixedDFPaper (j : ℕ) (k_fs : K) (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    ProbComp ((SMSpecDF Γ T Sig SS RS M CCoins E).Range q × EStateL Γ T Sig SS RS M E K I) :=
  simulateQ lImpl
    ((implEDFPaper (hooksLocalFixed cka prng fs mo j k_fs)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run esL)

@[expose] def runLocAtFixedDFPaper (j : ℕ) (k_fs : K) (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) : ProbComp Bool := do
  let r ← simulateQ lImpl
    ((simulateQ (implEDFPaper (hooksLocalFixed cka prng fs mo j k_fs)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esL)
  pure (authOut (2 + Δcka) mo.policy r.2 && (r.2.h.lastIdx == some j))

@[expose] def localAuthAtFixedDFPaper (j : ℕ) (k_fs : K) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocalFixed cka prng fs lam mo j k_fs).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLocAtFixedDFPaper cka prng fs Δcka qep mo j k_fs A { g, h }

def stepFDFPaper (j : ℕ) (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esF : EStateF Γ T Sig SS RS M E K I) (st : FSGameState SS RS T M E) :
    ProbComp (((SMSpecDF Γ T Sig SS RS M CCoins E).Range q ×
      EStateF Γ T Sig SS RS M E K I) × FSGameState SS RS T M E) :=
  (simulateQ (implFS fs)
    ((implEDFPaper (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run
      esF)).run st

@[expose] def runFDFPaper (j : ℕ) (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esF : EStateF Γ T Sig SS RS M E K I) (st : FSGameState SS RS T M E) : ProbComp Bool := do
  let r ← (simulateQ (implFS fs)
    ((simulateQ (implEDFPaper (hooksFS cka prng fs Δcka mo j)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esF)).run st
  pure r.2.win

omit [SampleableType KR] [SampleableType KC] in
theorem runPDFPaper_pure (b' : Bool) (esP : EStateP Γ T Sig SS RS M E K)
    (sp : PRFPRNG.GameState Sig I K) :
    runPDFPaper cka prng fs Δcka qep mo (pure b') esP sp =
      pure (authOut (2 + Δcka) mo.policy esP) := by
  simp [runPDFPaper, map_eq_bind_pure_comp]

omit [SampleableType KR] [SampleableType KC] in
theorem runLocDFPaper_pure (b' : Bool) (esL : EStateL Γ T Sig SS RS M E K I) :
    runLocDFPaper cka prng fs Δcka qep mo (pure b') esL =
      pure (authOut (2 + Δcka) mo.policy esL) := by
  simp [runLocDFPaper, map_eq_bind_pure_comp]

omit [SampleableType KR] [SampleableType KC] in
theorem runLocAtDFPaper_pure (j : ℕ) (b' : Bool) (esL : EStateL Γ T Sig SS RS M E K I) :
    runLocAtDFPaper cka prng fs Δcka qep mo j (pure b') esL =
      pure (authOut (2 + Δcka) mo.policy esL && (esL.h.lastIdx == some j)) := by
  simp [runLocAtDFPaper, map_eq_bind_pure_comp]

omit [SampleableType KR] [SampleableType KC] in
theorem runLocAtFixedDFPaper_pure (j : ℕ) (k_fs : K) (b' : Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    runLocAtFixedDFPaper cka prng fs Δcka qep mo j k_fs (pure b') esL =
      pure (authOut (2 + Δcka) mo.policy esL && (esL.h.lastIdx == some j)) := by
  simp [runLocAtFixedDFPaper, map_eq_bind_pure_comp]

omit [SampleableType KR] [SampleableType KC] in
theorem runPDFPaper_query_bind (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (k : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) :
    runPDFPaper cka prng fs Δcka qep mo (liftM (OracleSpec.query q) >>= k) esP sp =
      stepPDFPaper cka prng fs Δcka qep mo q esP sp >>= fun r =>
        runPDFPaper cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2 := by
  simp [runPDFPaper, stepPDFPaper, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp,
    bind_assoc]

omit [SampleableType KR] [SampleableType KC] in
theorem runLocDFPaper_query_bind (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (k : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    runLocDFPaper cka prng fs Δcka qep mo (liftM (OracleSpec.query q) >>= k) esL =
      stepLDFPaper cka prng fs Δcka qep mo q esL >>= fun r =>
        runLocDFPaper cka prng fs Δcka qep mo (k r.1) r.2 := by
  simp [runLocDFPaper, stepLDFPaper, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp,
    bind_assoc]

omit [SampleableType KR] [SampleableType KC] in
theorem runLocAtDFPaper_query_bind (j : ℕ) (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (k : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    runLocAtDFPaper cka prng fs Δcka qep mo j (liftM (OracleSpec.query q) >>= k) esL =
      stepLDFPaper cka prng fs Δcka qep mo q esL >>= fun r =>
        runLocAtDFPaper cka prng fs Δcka qep mo j (k r.1) r.2 := by
  simp [runLocAtDFPaper, stepLDFPaper, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp,
    bind_assoc]

omit [SampleableType KR] [SampleableType KC] in
theorem runLocAtFixedDFPaper_query_bind (j : ℕ) (k_fs : K)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (k : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    runLocAtFixedDFPaper cka prng fs Δcka qep mo j k_fs (liftM (OracleSpec.query q) >>= k) esL =
      stepLFixedDFPaper cka prng fs Δcka qep mo j k_fs q esL >>= fun r =>
        runLocAtFixedDFPaper cka prng fs Δcka qep mo j k_fs (k r.1) r.2 := by
  simp [runLocAtFixedDFPaper, stepLFixedDFPaper, simulateQ_bind, StateT.run_bind,
    map_eq_bind_pure_comp, bind_assoc]

omit [SampleableType KR] [SampleableType KC] in
theorem runFDFPaper_query_bind (j : ℕ)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (k : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q → SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esF : EStateF Γ T Sig SS RS M E K I) (st : FSGameState SS RS T M E) :
    runFDFPaper cka prng fs Δcka qep mo j (liftM (OracleSpec.query q) >>= k) esF st =
      stepFDFPaper cka prng fs Δcka qep mo j q esF st >>= fun r =>
        runFDFPaper cka prng fs Δcka qep mo j (k r.1.1) r.1.2 r.2 := by
  simp [runFDFPaper, stepFDFPaper, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp,
    bind_assoc]

theorem stepPDFPaper_abort (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) (hab : esP.abort = true) :
    ∀ r ∈ support (stepPDFPaper cka prng fs Δcka qep mo q esP sp), r.1.2.abort = true := by
  intro r hr
  rcases q with n | ((q14 | P) | df)
  · exact stepPDF_abort cka prng fs Δcka qep mo (.inl n) esP sp hab r hr
  · exact stepPDF_abort cka prng fs Δcka qep mo (.inr (.inl (.inl q14))) esP sp hab r hr
  · simp only [stepPDFPaper, implEDFPaper, QueryImpl.add_apply, corrEPaper, StateT.run_bind,
      StateT.run_get, pure_bind, hab, Bool.true_or, ↓reduceIte, StateT.run_pure, simulateQ_pure,
      support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hab
  · exact stepPDF_abort cka prng fs Δcka qep mo (.inr (.inr df)) esP sp hab r hr

theorem runPDFPaper_abort (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K} (hab : esP.abort = true) :
    𝒟[runPDFPaper cka prng fs Δcka qep mo oa esP sp] {true} = 0 :=
  runPDFG_abort prng Δcka
    (implEDFPaper (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) mo.policy
    (stepPDFPaper_abort cka prng fs Δcka qep mo) oa hab

theorem runPDFPaper_abort_le (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K} (hab : esP.abort = true)
    (rhs : ℝ≥0∞) :
    𝒟[runPDFPaper cka prng fs Δcka qep mo oa esP sp] {true} ≤ rhs := by
  rw [runPDFPaper_abort cka prng fs Δcka qep mo oa hab]
  exact zero_le

omit [Inhabited E] [SampleableType KR] [SampleableType KC] in
theorem leComp_corrEPaper_PRNG_local
    (P : Party)
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K}
    {esL : EStateL Γ T Sig SS RS M E K I}
    (hsync : SyncPL Δcka mo esP sp esL) :
    LeComp (StepRel Δcka mo)
      ((simulateQ (pImpl prng)
        ((corrEPaper (hooksPRNG cka prng fs mo) mo.policy P).run esP)).run sp)
      (simulateQ lImpl
        ((corrEPaper (hooksLocal cka prng fs mo) mo.policy P).run esL)) :=
  leComp_corrEG_PRNG_local cka prng fs Δcka mo
    (fun s Q => s.corrAllowedPaper Q) (fun s Q => s.afterCorr Q) P hsync
    (eraseSt_corrAllowedPaper hsync.g_eq P) (eraseSt_afterCorr hsync.g_eq P)
    rfl rfl rfl rfl
    (comp_inv_afterCorr esL.g (2 + Δcka) (by omega) P
      (fun r hr => (hsync.trans_epoch r hr).1) hsync.comp_inv)

theorem leComp_stepPDFPaper_stepLDFPaper (hauth : mo.auth = true)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K}
    {esL : EStateL Γ T Sig SS RS M E K I}
    (hsync : SyncPL Δcka mo esP sp esL) :
    LeComp (StepRel Δcka mo)
      (stepPDFPaper cka prng fs Δcka qep mo q esP sp)
      (stepLDFPaper cka prng fs Δcka qep mo q esL) := by
  rcases q with n | ((q14 | P) | df)
  · exact leComp_stepPDF_stepLDF cka prng fs Δcka qep mo hauth (.inl n) hsync
  · exact leComp_stepPDF_stepLDF cka prng fs Δcka qep mo hauth (.inr (.inl (.inl q14))) hsync
  · exact leComp_corrEPaper_PRNG_local cka prng fs Δcka mo P hsync
  · exact leComp_stepPDF_stepLDF cka prng fs Δcka qep mo hauth (.inr (.inr df)) hsync

theorem runPDFPaper_le_runLocDFPaper (hauth : mo.auth = true)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K}
    {esL : EStateL Γ T Sig SS RS M E K I}
    (hsync : SyncPL Δcka mo esP sp esL) :
    𝒟[runPDFPaper cka prng fs Δcka qep mo oa esP sp] {true} ≤
      𝒟[runLocDFPaper cka prng fs Δcka qep mo oa esL] {true} :=
  runPDFG_le_runLocDFG prng Δcka mo
    (implEDFPaper (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    (implEDFPaper (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) mo.policy
    (stepPDFPaper_abort cka prng fs Δcka qep mo)
    (fun q _ _ _ hs => leComp_stepPDFPaper_stepLDFPaper cka prng fs Δcka qep mo hauth q hs)
    oa hsync

omit [SampleableType KR] [SampleableType KC] in
theorem evalDist_runPDFPaper_eq (tL : Option ℕ) (t : ℕ)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) :
    𝒟[do
      let x ← (simulateQ (pImpl prng)
        ((simulateQ (implEDFPaper (hooksPRNG cka prng fs ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
          (Config.auth t) ⟨true, tL, t⟩) oa).run esP)).run sp
      pure (authOut (2 + Δcka) ⟨true, tL, t⟩ x.1.2)] =
    𝒟[runPDFPaper cka prng fs Δcka qep ⟨true, tL, t⟩ oa esP sp] := by
  simp [runPDFPaper, Mode.cfg, Mode.policy, map_eq_bind_pure_comp]

theorem branch_redPRNGAuthDFPaper_le_localAuthDFPaper (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuthDFPaper cka prng fs lam Δcka qep tL t A)] {true} ≤
      𝒟[localAuthDFPaper cka prng fs lam Δcka qep tL t A] {true} := by
  let mo : Mode := ⟨true, tL, t⟩
  have hred : redPRNGAuthDFPaper cka prng fs lam Δcka qep tL t A =
      (show PRFPRNG.AdversaryComp Sig I K Bool from do
        let (vpOpt, h₁) ← (initPRNG cka prng fs lam mo).run {}
        match vpOpt with
        | none => pure false
        | some (vpA, vpB) => do
          let g₀ : Ctx Γ T (Option Sig) SS RS M E :=
            { st := fun | .A => vpA | .B => vpB, b := false }
          let res ← (simulateQ (implEDFPaper (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip
            mo.cfg mo.policy) A).run { g := g₀, h := h₁, abort := false }
          pure (authOut (2 + Δcka) mo.policy res.2)) := by
    simp only [redPRNGAuthDFPaper, authSimDFPaper, engRunDFPaper, bind_assoc, Mode.cfg, Mode.policy, mo]
    congr 1; funext ⟨vp, h⟩; cases vp with
    | none => simp
    | some vAB => rcases vAB with ⟨vA, vB⟩; simp only [pure_bind, bind_assoc]; congr 1
  rw [hred]
  exact branch_initPRNG_le_localAuthDFG cka prng fs lam Δcka mo
    (implEDFPaper (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    (implEDFPaper (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) mo.policy
    A (fun _ _ _ hs => runPDFPaper_le_runLocDFPaper cka prng fs Δcka qep mo rfl A hs)

theorem stepLDFPaper_sessInv (hauth : mo.auth = true) {q rem : ℕ}
    (q_sm : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esL : EStateL Γ T Sig SS RS M E K I) (hS : SessInv mo q rem esL) :
    (∀ t, q_sm = .inl t →
      ∀ r ∈ support (stepLDFPaper cka prng fs Δcka qep mo (.inl t) esL),
        SessInv mo q rem r.2) ∧
    (∀ q_inr, q_sm = .inr q_inr → 0 < rem →
      ∀ r ∈ support (stepLDFPaper cka prng fs Δcka qep mo (.inr q_inr) esL),
        SessInv mo q (rem - 1) r.2) := by
  refine ⟨fun t _ r hr =>
    (stepLDF_sessInv cka prng fs Δcka qep mo hauth (.inl t) esL hS).1 t rfl r hr, ?_⟩
  intro q_inr _ hrem r hr
  rcases q_inr with (q14 | P) | df
  · exact (stepLDF_sessInv cka prng fs Δcka qep mo hauth
      (.inr (.inl (.inl q14))) esL hS).2 _ rfl hrem r hr
  · exact corrEG_sessInv cka prng fs mo (fun s Q => s.corrAllowedPaper Q) (fun s Q => s.afterCorr Q)
      P esL hS hrem rfl rfl hr
  · exact (stepLDF_sessInv cka prng fs Δcka qep mo hauth (.inr (.inr df)) esL hS).2 _ rfl hrem r hr

theorem runLocDFPaper_le_sum_runLocAtDFPaper (hauth : mo.auth = true) {q rem : ℕ}
    {p : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain → Prop} [DecidablePred p]
    (hp_inl : ∀ t, ¬ p (.inl t)) (hp_inr : ∀ t, p (.inr t))
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (hq : oa.IsQueryBoundP p rem)
    (esL : EStateL Γ T Sig SS RS M E K I) (hS : SessInv mo q rem esL) :
    𝒟[runLocDFPaper cka prng fs Δcka qep mo oa esL] {true} ≤
      ∑ j ∈ Finset.range q, 𝒟[runLocAtDFPaper cka prng fs Δcka qep mo j oa esL] {true} :=
  runLocDFG_le_sum_runLocAtDFG Δcka mo
    (implEDFPaper (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) mo.policy
    (fun q_sm esL hS => stepLDFPaper_sessInv cka prng fs Δcka qep mo hauth q_sm esL hS)
    hp_inl hp_inr oa hq esL hS

theorem localAuthDFPaper_le_sum_localAuthAtDFPaper (tL : Option ℕ) (t q : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    𝒟[localAuthDFPaper cka prng fs lam Δcka qep tL t A] {true} ≤
      ∑ j ∈ Finset.range q, 𝒟[localAuthAtDFPaper cka prng fs lam Δcka qep j tL t A] {true} :=
  localAuthDFG_le_sum_localAuthAtDFG cka prng fs lam Δcka ⟨true, tL, t⟩
    (implEDFPaper (hooksLocal cka prng fs ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
      (Mode.cfg ⟨true, tL, t⟩) (Mode.policy ⟨true, tL, t⟩))
    (Mode.policy ⟨true, tL, t⟩)
    (fun q_sm esL hS => stepLDFPaper_sessInv cka prng fs Δcka qep ⟨true, tL, t⟩ rfl q_sm esL hS)
    A hq

theorem stepLFixedDFPaper_eq_of_lt {j : ℕ} (k_fs : K)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    {esL : EStateL Γ T Sig SS RS M E K I} (hlt : j < esL.h.sessions.length) :
    stepLFixedDFPaper cka prng fs Δcka qep mo j k_fs q esL =
      stepLDFPaper cka prng fs Δcka qep mo q esL := by
  rcases q with n | ((q14 | P) | df)
  · exact stepLFixedDF_eq_of_lt cka prng fs Δcka qep mo k_fs (.inl n) hlt
  · exact stepLFixedDF_eq_of_lt cka prng fs Δcka qep mo k_fs (.inr (.inl (.inl q14))) hlt
  · simp [stepLFixedDFPaper, stepLDFPaper, implEDFPaper, QueryImpl.add_apply, corrEPaper,
      hooksLocalFixed, hooksLocal, StateT.run_bind, StateT.run_get, pure_bind]
  · exact stepLFixedDF_eq_of_lt cka prng fs Δcka qep mo k_fs (.inr (.inr df)) hlt

theorem mem_support_stepLDFPaper_sessions_le
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esL : EStateL Γ T Sig SS RS M E K I)
    {r : (SMSpecDF Γ T Sig SS RS M CCoins E).Range q × EStateL Γ T Sig SS RS M E K I}
    (hr : r ∈ support (stepLDFPaper cka prng fs Δcka qep mo q esL)) :
    esL.h.sessions.length ≤ r.2.h.sessions.length := by
  rcases q with n | ((q14 | P) | df)
  · exact mem_support_stepLDF_sessions_le cka prng fs Δcka qep mo (.inl n) esL hr
  · exact mem_support_stepLDF_sessions_le cka prng fs Δcka qep mo (.inr (.inl (.inl q14))) esL hr
  · exact corrEG_sessions_le cka prng fs mo (fun s Q => s.corrAllowedPaper Q)
      (fun s Q => s.afterCorr Q) P esL hr
  · exact mem_support_stepLDF_sessions_le cka prng fs Δcka qep mo (.inr (.inr df)) esL hr

theorem evalDist_runLocAtDFPaper_eq_fixed_of_lt {j : ℕ} (k_fs : K)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esL : EStateL Γ T Sig SS RS M E K I} (hlt : j < esL.h.sessions.length) :
    𝒟[runLocAtDFPaper cka prng fs Δcka qep mo j oa esL] {true} =
      𝒟[runLocAtFixedDFPaper cka prng fs Δcka qep mo j k_fs oa esL] {true} :=
  evalDist_runLocAtDFG_eq_fixed_of_lt Δcka
    (implEDFPaper (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    (fun k => implEDFPaper (hooksLocalFixed cka prng fs mo j k) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    mo.policy k_fs
    (fun q _ hlt' => stepLFixedDFPaper_eq_of_lt cka prng fs Δcka qep mo k_fs q hlt')
    (fun q esL' _ hr => mem_support_stepLDFPaper_sessions_le cka prng fs Δcka qep mo q esL' hr)
    oa hlt

theorem shiftLe_stepLDFPaper {j : ℕ}
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    {esL : EStateL Γ T Sig SS RS M E K I}
    (hle : esL.h.sessions.length ≤ j) (hinv : TabSessInv mo esL.h) :
    ShiftLe mo j (fun r => r.2.h)
      (stepLDFPaper cka prng fs Δcka qep mo q esL)
      (fun k_fs => stepLFixedDFPaper cka prng fs Δcka qep mo j k_fs q esL) := by
  rcases q with n | ((q14 | P) | df)
  · exact shiftLe_stepLDF cka prng fs Δcka qep mo (.inl n) hle hinv
  · exact shiftLe_stepLDF cka prng fs Δcka qep mo (.inr (.inl (.inl q14))) hle hinv
  · exact corrEG_shiftLe cka prng fs mo (fun s Q => s.corrAllowedPaper Q)
      (fun s Q => s.afterCorr Q) P hle hinv
  · exact shiftLe_stepLDF cka prng fs Δcka qep mo (.inr (.inr df)) hle hinv

theorem evalDist_runLocAtDFPaper_le_fixed {j : ℕ}
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esL : EStateL Γ T Sig SS RS M E K I}
    (hle : esL.h.sessions.length ≤ j) (hinv : TabSessInv mo esL.h) :
    𝒟[runLocAtDFPaper cka prng fs Δcka qep mo j oa esL] {true} ≤
      𝒟[($ᵗ K : ProbComp K) >>= fun k_fs =>
        runLocAtFixedDFPaper cka prng fs Δcka qep mo j k_fs oa esL] {true} :=
  evalDist_runLocAtDFG_le_fixed Δcka mo
    (implEDFPaper (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    (fun k => implEDFPaper (hooksLocalFixed cka prng fs mo j k) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    mo.policy
    (fun k q _ hlt => stepLFixedDFPaper_eq_of_lt cka prng fs Δcka qep mo k q hlt)
    (fun q esL' _ hr => mem_support_stepLDFPaper_sessions_le cka prng fs Δcka qep mo q esL' hr)
    (fun q _ hle' hinv' => shiftLe_stepLDFPaper cka prng fs Δcka qep mo q hle' hinv')
    oa hle hinv

theorem localAuthAtDFPaper_le_localAuthAtFixedDFPaper (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthAtDFPaper cka prng fs lam Δcka qep j tL t A] {true} ≤
      𝒟[($ᵗ K : ProbComp K) >>= fun k_fs =>
        localAuthAtFixedDFPaper cka prng fs lam Δcka qep j k_fs tL t A] {true} :=
  localAuthAtDFG_le_localAuthAtFixedDFG cka prng fs lam Δcka ⟨true, tL, t⟩
    (implEDFPaper (hooksLocal cka prng fs ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
      (Mode.cfg ⟨true, tL, t⟩) (Mode.policy ⟨true, tL, t⟩))
    (fun k => implEDFPaper (hooksLocalFixed cka prng fs ⟨true, tL, t⟩ j k) (2 + Δcka) qep fs.maxSkip
      (Mode.cfg ⟨true, tL, t⟩) (Mode.policy ⟨true, tL, t⟩))
    (Mode.policy ⟨true, tL, t⟩) j
    (fun k q _ hlt => stepLFixedDFPaper_eq_of_lt cka prng fs Δcka qep ⟨true, tL, t⟩ k q hlt)
    (fun q esL' _ hr => mem_support_stepLDFPaper_sessions_le cka prng fs Δcka qep ⟨true, tL, t⟩ q esL' hr)
    (fun q _ hle' hinv' => shiftLe_stepLDFPaper cka prng fs Δcka qep ⟨true, tL, t⟩ q hle' hinv') A

omit [SampleableType KR] [SampleableType KC] in
theorem evalDist_runFDFPaper_eq_one_of_win (j : ℕ)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esF : EStateF Γ T Sig SS RS M E K I) (st : FSGameState SS RS T M E)
    (hwin : st.win = true) :
    𝒟[runFDFPaper cka prng fs Δcka qep mo j oa esF st] {true} = 1 :=
  evalDist_runFDFG_eq_one_of_win fs
    (implEDFPaper (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    oa esF st hwin

theorem stepLFixedDFPaper_preserves_LHSDead (hmo : mo.auth = true) (j : ℕ) (k_fs : K)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esL : EStateL Γ T Sig SS RS M E K I) (hdead : LHSDead Δcka mo j esL) :
    ∀ r ∈ support (stepLFixedDFPaper cka prng fs Δcka qep mo j k_fs q esL),
      LHSDead Δcka mo j r.2 := by
  intro r hr
  rcases q with n | ((q14 | P) | df)
  · exact stepLFixedDF_preserves_LHSDead cka prng fs Δcka qep mo hmo j k_fs (.inl n) esL hdead r hr
  · exact stepLFixedDF_preserves_LHSDead cka prng fs Δcka qep mo hmo j k_fs
      (.inr (.inl (.inl q14))) esL hdead r hr
  · exact corrEG_preserves_LHSDead cka prng fs Δcka mo j k_fs
      (fun s Q => s.corrAllowedPaper Q) (fun s Q => s.afterCorr Q) P esL hdead rfl rfl hr
  · exact stepLFixedDF_preserves_LHSDead cka prng fs Δcka qep mo hmo j k_fs
      (.inr (.inr df)) esL hdead r hr

theorem evalDist_runLocAtFixedDFPaper_eq_zero_of_dead (hmo : mo.auth = true) (j : ℕ) (k_fs : K)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) (hdead : LHSDead Δcka mo j esL) :
    𝒟[runLocAtFixedDFPaper cka prng fs Δcka qep mo j k_fs oa esL] {true} = 0 :=
  evalDist_runLocAtFixedDFG_eq_zero_of_dead Δcka mo
    (implEDFPaper (hooksLocalFixed cka prng fs mo j k_fs) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    j (stepLFixedDFPaper_preserves_LHSDead cka prng fs Δcka qep mo hmo j k_fs) oa esL hdead

omit [SampleableType KR] [SampleableType KC] in
theorem evalDist_runLocAtFixedDFPaper_eq_zero_of_not_validGuess (j : ℕ) (k_fs : K)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = false)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    𝒟[runLocAtFixedDFPaper cka prng fs Δcka qep mo j k_fs oa esL] {true} = 0 :=
  evalDist_runLocAtFixedDFG_eq_zero_of_not_validGuess Δcka
    (implEDFPaper (hooksLocalFixed cka prng fs mo j k_fs) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    mo.policy j hvg oa esL

omit [SampleableType KR] [SampleableType KC] in
theorem leComp_corrEPaper (j : ℕ) (k_fs : K)
    (hauth : mo.auth = true)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (P : Party)
    {esL : EStateL Γ T Sig SS RS M E K I}
    {esF : EStateF Γ T Sig SS RS M E K I}
    {st : FSGameState SS RS T M E}
    (hs : SyncLFS fs Δcka qep mo j k_fs esL esF st) :
    LeComp (StepRelFS fs Δcka qep mo j k_fs)
      (simulateQ lImpl
        ((corrEPaper (hooksLocalFixed cka prng fs mo j k_fs) mo.policy P).run esL))
      ((simulateQ (implFS fs)
        ((corrEPaper (hooksFS cka prng fs Δcka mo j) mo.policy P).run esF)).run st) := by
  refine leComp_corrEG_LFS cka prng fs Δcka qep mo j k_fs
    (fun s Q => s.corrAllowedPaper Q) (fun s Q => s.afterCorr Q) hauth hvg P hs
    (by simp only [GameState.corrAllowedPaper, ← hs.hchallF, hs.hchall])
    (by simp only [Policy.leakDoom, Policy.corrDoom, GameState.afterCorr, GameState.leak,
          ← hs.hepoch, ← hs.htL, ← hs.hleaks])
    { hs with
      htL := by simp [GameState.afterCorr, GameState.leak, hs.htL, hs.hepoch]
      hcomp := by simp [GameState.afterCorr, GameState.leak, hs.htrans, hs.hcomp]
      hcomp_inv := comp_inv_afterCorr esL.g (2 + Δcka) (by omega) P
        (fun r hr => by rw [← hs.htcur_epoch r.pos.sender]; exact (hs.htrans_wf r hr).2.2.1)
        hs.hcomp_inv
      hleaks := by simp [GameState.afterCorr, GameState.leak, hs.htL, hs.hepoch, hs.hleaks]
      hcorrs := by simp [GameState.afterCorr, GameState.leak, hs.hepoch, hs.hcorrs]
      hcorr_sync := fun corrAt hcorr => by
        obtain ⟨hsJ, hqep, hheal, hcomp_mem⟩ := hs.hcorr_sync corrAt hcorr
        exact ⟨hsJ, hqep, healedBy_leak_false_of_false hheal, fun r hr hepoch_r hlt_r =>
          List.mem_append_right _ (hcomp_mem r hr hepoch_r hlt_r)⟩ }
    (fun hep => by
      dsimp only [GameState.afterCorr, GameState.leak]
      exact healedBy_leak_false_of_le (by omega) (by cases P <;> omega))
    rfl

theorem leComp_stepLFixedDFPaper_stepFDFPaper (j : ℕ) (k_fs : K)
    (hauth : mo.auth = true)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    {esL : EStateL Γ T Sig SS RS M E K I}
    {esF : EStateF Γ T Sig SS RS M E K I}
    {st : FSGameState SS RS T M E}
    (hs : SyncLFS fs Δcka qep mo j k_fs esL esF st) :
    LeComp (StepRelFS fs Δcka qep mo j k_fs)
      (stepLFixedDFPaper cka prng fs Δcka qep mo j k_fs q esL)
      (stepFDFPaper cka prng fs Δcka qep mo j q esF st) := by
  rcases q with n | ((q14 | P) | df)
  · exact leComp_stepLFixedDF_stepFDF cka prng fs Δcka qep mo j k_fs hauth hvg (.inl n) hs
  · exact leComp_stepLFixedDF_stepFDF cka prng fs Δcka qep mo j k_fs hauth hvg
      (.inr (.inl (.inl q14))) hs
  · exact leComp_corrEPaper cka prng fs Δcka qep mo j k_fs hauth hvg P hs
  · exact leComp_stepLFixedDF_stepFDF cka prng fs Δcka qep mo j k_fs hauth hvg (.inr (.inr df)) hs

theorem runLocAtFixedDFPaper_le_runFDFPaper (j : ℕ) (k_fs : K)
    (hauth : mo.auth = true)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esL : EStateL Γ T Sig SS RS M E K I}
    {esF : EStateF Γ T Sig SS RS M E K I}
    {st : FSGameState SS RS T M E}
    (hs : SyncLFS fs Δcka qep mo j k_fs esL esF st) :
    𝒟[runLocAtFixedDFPaper cka prng fs Δcka qep mo j k_fs oa esL] {true} ≤
      𝒟[runFDFPaper cka prng fs Δcka qep mo j oa esF st] {true} :=
  runLocAtFixedDFG_le_runFDFG fs Δcka qep mo
    (implEDFPaper (hooksLocalFixed cka prng fs mo j k_fs) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    (implEDFPaper (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
    j k_fs (stepLFixedDFPaper_preserves_LHSDead cka prng fs Δcka qep mo hauth j k_fs)
    (fun q _ _ _ hs' => leComp_stepLFixedDFPaper_stepFDFPaper cka prng fs Δcka qep mo j k_fs hauth hvg q hs')
    oa hs

@[expose] def runFSDFPaper (j : ℕ) (b : Bool) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    FSAEAD.AdversaryComp SS RS (Header T) M E
      (Option (Bool × EState (PartyState Γ T Sig (Option SS) (Option RS)) M (Header T × E)
        (FSState T Sig K I SS RS E))) :=
  engRunDFPaper (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy
    (initFS cka prng fs lam mo j) {} b A

theorem localAuthAtFixedDFPaper_le_runFSDFPaper (j : ℕ) (k_fs : K) (b_fs : Bool)
    (tL : Option ℕ) (t : ℕ) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthAtFixedDFPaper cka prng fs lam Δcka qep j k_fs tL t A] {true} ≤
      𝒟[(simulateQ (implFS fs) (runFSDFPaper cka prng fs lam Δcka qep ⟨true, tL, t⟩ j false A)).run
          (FSAEAD.initState fs k_fs b_fs) >>= fun z => pure z.2.win] {true} := by
  have hfs : runFSDFPaper cka prng fs lam Δcka qep ⟨true, tL, t⟩ j false A = (do
      let (vpOpt, h₁) ← (initFS cka prng fs lam ⟨true, tL, t⟩ j).run {}
      match vpOpt with
      | none => pure none
      | some (vpA, vpB) => do
        let g₀ : Ctx Γ T Sig (Option SS) (Option RS) M E :=
          { st := fun | .A => vpA | .B => vpB, b := false }
        let res ← (simulateQ (implEDFPaper (hooksFS cka prng fs Δcka ⟨true, tL, t⟩ j) (2 + Δcka) qep
          fs.maxSkip (Mode.cfg ⟨true, tL, t⟩) (Mode.policy ⟨true, tL, t⟩)) A).run
          { g := g₀, h := h₁, abort := false }
        pure (some res)) := by
    simp only [runFSDFPaper, engRunDFPaper]
    congr 1; funext ⟨vp, h⟩; cases vp with
    | none => rfl
    | some vAB => rcases vAB with ⟨vA, vB⟩; rfl
  rw [hfs]
  exact localAuthAtFixedDFG_le_runFSDFG cka prng fs lam Δcka qep ⟨true, tL, t⟩ ⟨true, tL, t⟩ j k_fs b_fs
    (implEDFPaper (hooksLocalFixed cka prng fs ⟨true, tL, t⟩ j k_fs) (2 + Δcka) qep fs.maxSkip
      (Mode.cfg ⟨true, tL, t⟩) (Mode.policy ⟨true, tL, t⟩))
    (implEDFPaper (hooksFS cka prng fs Δcka ⟨true, tL, t⟩ j) (2 + Δcka) qep fs.maxSkip
      (Mode.cfg ⟨true, tL, t⟩) (Mode.policy ⟨true, tL, t⟩))
    rfl rfl (stepLFixedDFPaper_preserves_LHSDead cka prng fs Δcka qep ⟨true, tL, t⟩ rfl j k_fs)
    (fun hvg q _ _ _ hs => leComp_stepLFixedDFPaper_stepFDFPaper cka prng fs Δcka qep
      ⟨true, tL, t⟩ j k_fs rfl hvg q hs) A

theorem localAuthAtDFPaper_le_fsWinDFPaper (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthAtDFPaper cka prng fs lam Δcka qep j tL t A] {true} ≤
      FSAEAD.advantage fs (redFSAuthDFPaper cka prng fs lam Δcka qep j tL t A) :=
  localAuthAtDFG_le_fsWinDFG fs _ _ _
    (localAuthAtDFPaper_le_localAuthAtFixedDFPaper cka prng fs lam Δcka qep j tL t A)
    (fun k_fs b_fs => localAuthAtFixedDFPaper_le_runFSDFPaper cka prng fs lam Δcka qep j k_fs b_fs tL t A)

theorem lemma11_df_paper_proof (tL : Option ℕ) (t q : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuthDFPaper cka prng fs lam Δcka qep tL t A)] {true} ≤
      ∑ j ∈ Finset.range q,
        FSAEAD.advantage fs (redFSAuthDFPaper cka prng fs lam Δcka qep j tL t A) := by
  refine le_trans (branch_redPRNGAuthDFPaper_le_localAuthDFPaper cka prng fs lam Δcka qep tL t A)
    ?_
  refine le_trans (localAuthDFPaper_le_sum_localAuthAtDFPaper cka prng fs lam Δcka qep tL t q A hq)
    ?_
  exact Finset.sum_le_sum fun j _ =>
    localAuthAtDFPaper_le_fsWinDFPaper cka prng fs lam Δcka qep j tL t A

end CryptoGames.SM.Construction.AuthL11
