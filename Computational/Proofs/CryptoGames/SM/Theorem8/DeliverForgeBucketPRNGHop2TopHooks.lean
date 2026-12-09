/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
import VCVio.OracleComp.EvalDist.Measure

public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal MeasureTheory
open CryptoGames CryptoGames.CKA CryptoGames.PRFPRNG CryptoGames.FSAEAD CryptoGames.SM
open CryptoGames.SM.Engine CryptoGames.SM.Construction

namespace CryptoGames.SM.Construction.DeliverForge

-- Unified postLeak + corrRoot Hop-2 top / lc-slice coupling hooks (parameterized by epoch `t`).

section TopHooks

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}

@[simp]
theorem simulateQ_pImpl_liftPBucket
    [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) {α : Type}
    (q : PRFPRNG.AdversaryComp Sig I K α)
    (s : PRNGBucketState T Sig K I) :
    simulateQ (AuthL11.pImpl prng) ((liftPBucket q).run s) =
      (simulateQ (AuthL11.pImpl prng) q >>= fun a => pure (a, s)) := by
  simp [liftPBucket, StateT.run_lift, simulateQ_bind, map_eq_bind_pure_comp]

@[expose] def RelCacheBucket
    (cp : Option (T × Option Sig × K)) (cl : Option (T × Sig × K)) : Prop :=
  (cp = none ∧ cl = none) ∨
  ∃ Tc σp σl k, cp = some (Tc, σp, k) ∧ cl = some (Tc, σl, k) ∧ (∀ s, σp = some s → s = σl)

structure RelVPBucket (ep : ℕ) (P : Party)
    (vpP : VP Γ T (Option Sig) SS RS) (vpL : VP Γ T Sig SS RS) : Prop where
  id_P : vpP.id = P
  tcur_P : vpP.tcur = ep
  id_L : vpL.id = P
  tcur_L : vpL.tcur = ep
  γ_eq : vpP.γ = vpL.γ
  Tcur_eq : vpP.curCkaMsg = vpL.curCkaMsg
  vS_eq : vpP.vS = vpL.vS
  vR_eq : ∀ t', vpP.vR t' = vpL.vR t'
  root_eq : ∀ s, vpP.root = some s → s = vpL.root

theorem leComp_lookupBucketF_ne
    [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (t t0 : ℕ) (ik : I)
    (hP : PRNGBucketState T Sig K I) (sp : PRFPRNG.GameState Sig I K)
    (hL : LocalBucketState T Sig K I)
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t') (hne : t0 ≠ t) :
    AuthL11.LeComp (fun rP rL =>
        rP.1.1 = rL.1 ∧ rP.2 = sp ∧
        rP.1.2.cache = hP.cache ∧ rP.1.2.corrRoot = hP.corrRoot ∧ rP.1.2.lc = hP.lc ∧
        rL.2.cache = hL.cache ∧ rL.2.lc = hL.lc ∧
        (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧
        rL.2.fTable t = hL.fTable t)
      ((simulateQ (AuthL11.pImpl prng)
        ((lookupPRNGBucketF (T := T) (Sig := Sig) t0 ik).run hP)).run sp)
      (simulateQ AuthL11.lImpl
        ((lookupLocalBucketF (T := T) (Sig := Sig) t0 ik).run hL)) := by
  unfold lookupPRNGBucketF lookupLocalBucketF
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [hft t0 hne]
  cases hlk : (hL.fTable t0).lookup ik with
  | some k =>
    simp only [StateT.run_pure, simulateQ_pure]
    exact AuthL11.LeComp.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hft, rfl⟩
  | none =>
    simp only [StateT.run_bind, simulateQ_bind, AuthL11.simulateQ_pImpl_run_lift_sampleT,
      AuthL11.simulateQ_lImpl_run_lift_sampleT, bind_assoc]
    refine AuthL11.LeComp.sample_bind ($ᵗ K) fun k _ => ?_
    simp only [pure_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
    refine AuthL11.LeComp.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun t' ht' => ?_, ?_⟩
    · by_cases heq : t' = t0
      · subst heq; simp
      · simp [heq, hft t' ht']
    · simp [hne.symm]

theorem leComp_challPrf_lookupLocalBucketF
    [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (t : ℕ) (ik : I)
    (sp : PRFPRNG.GameState Sig I K) (hL : LocalBucketState T Sig K I)
    (hb : sp.b = true) (htab : sp.table = hL.fTable t) :
    AuthL11.LeComp
      (fun (r1 : Option (Sig × K) × PRFPRNG.GameState Sig I K)
           (r2 : K × LocalBucketState T Sig K I) =>
        r1.1 = none ∨
        (r1.1 = some ((prng.up sp.σ ik).1, r2.1) ∧
          r2.2.cache = hL.cache ∧ r2.2.lc = hL.lc ∧
          r1.2.σ = sp.σ ∧ r1.2.b = true ∧
          (∀ t', t' ≠ t → r2.2.fTable t' = hL.fTable t') ∧
          r1.2.table = r2.2.fTable t))
      ((PRFPRNG.challPrfImpl prng ik).run sp)
      (simulateQ AuthL11.lImpl
        ((lookupLocalBucketF (T := T) (Sig := Sig) t ik).run hL)) := by
  rw [AuthL11.run_challPrfImpl]
  by_cases hbad : (sp.corr || sp.prng) = true
  · simp only [hbad, ↓reduceIte]
    exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
  · unfold lookupLocalBucketF
    simp only [hbad, hb, Bool.false_eq_true, ↓reduceIte, htab,
      StateT.run_bind, StateT.run_get, pure_bind]
    cases hlk : (hL.fTable t).lookup ik with
    | some k =>
      simp only [StateT.run_pure, simulateQ_pure]
      exact AuthL11.LeComp.pure (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩)
    | none =>
      simp only [StateT.run_bind, simulateQ_bind,
        AuthL11.simulateQ_lImpl_run_lift_sampleT, bind_assoc]
      refine AuthL11.LeComp.sample_bind ($ᵗ K) fun k _ => ?_
      simp only [pure_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
      refine AuthL11.LeComp.pure (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, fun t' ht' => ?_, ?_⟩)
      · simp [ht']
      · simp

theorem eraseSt_postLeak {St1 St2 Msg C : Type} {tL : Option ℕ}
    {g1 : SM.GameState St1 Msg C} {g2 : SM.GameState St2 Msg C}
    (hg : AuthL11.eraseSt g1 = AuthL11.eraseSt g2) :
    postLeak tL g1 = postLeak tL g2 := by
  have htl : g1.tL = g2.tL := congrArg SM.GameState.tL hg
  simp only [postLeak, htl]

theorem postLeak_epMgmt {St Msg C : Type} {tL : Option ℕ} {Δ qep : ℕ} {P : Party} {bad : Bool}
    {g s₁ : SM.GameState St Msg C} (hpl : postLeak tL g = true)
    (hep : g.epMgmt Δ qep P bad = some s₁) : postLeak tL s₁ = true := by
  cases htl : g.tL with
  | none => simp [postLeak, htl] at hpl
  | some cur =>
    simp only [postLeak, htl] at hpl
    unfold SM.GameState.epMgmt at hep
    by_cases hs : P.sendsIn (g.epoch P + 1) = true
    · simp only [hs, ↓reduceIte] at hep
      by_cases hq : qep < g.epoch P + 1
      · simp [hq] at hep
      · simp only [hq, ↓reduceIte, Option.some.injEq] at hep; subst hep
        split
        · simp only [postLeak, SM.GameState.leak, htl, SM.maxOpt]
          cases tL with
          | none => rfl
          | some l => simp only [ltOpt, decide_eq_true_eq] at hpl ⊢; omega
        · simp [postLeak, htl, hpl]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hep
      by_cases hq : qep < g.epoch P
      · simp [hq] at hep
      · simp only [hq, ↓reduceIte, Option.some.injEq] at hep; subst hep; simp [postLeak, htl, hpl]

theorem postLeak_epMgmt_of_sendsIn_false {St Msg C : Type}
    {Δ qep : ℕ} {P : Party} {bad : Bool} {g s₁ : SM.GameState St Msg C}
    (hns : P.sendsIn (g.epoch P + 1) = false) (hep : g.epMgmt Δ qep P bad = some s₁) :
    s₁ = g := by
  unfold SM.GameState.epMgmt at hep; simp only [hns, Bool.false_eq_true, ↓reduceIte] at hep
  split at hep <;> simp at hep; exact hep.symm

theorem postLeak_afterCorr_of_ge_healEpoch {St Msg C : Type} {tL : Option ℕ}
    {g : SM.GameState St Msg C} {P : Party} (hge : healEpoch tL ≤ g.epoch P) :
    postLeak tL (g.afterCorr P) = true := by
  have hle_max : g.epoch P ≤ max (g.epoch .A) (g.epoch .B) := by cases P <;> simp
  have hlt_max : ltOpt tL (max (g.epoch .A) (g.epoch .B)) = true := by
    cases tL with | none => rfl | some l => simp only [healEpoch, ltOpt, decide_eq_true_eq] at hge ⊢; omega
  cases htl : g.tL with
  | none => simp [SM.GameState.afterCorr, SM.GameState.leak, postLeak, htl, SM.maxOpt, hlt_max]
  | some cur =>
    simp only [SM.GameState.afterCorr, SM.GameState.leak, postLeak, htl, SM.maxOpt]
    cases tL with | none => rfl | some l => simp only [ltOpt, decide_eq_true_eq] at hlt_max ⊢; omega

theorem postLeak_afterCorr_mono {St Msg C : Type} {tL : Option ℕ}
    {g : SM.GameState St Msg C} {P : Party} (hpl : postLeak tL g = true) :
    postLeak tL (g.afterCorr P) = true := by
  cases htl : g.tL with
  | none => simp [postLeak, htl] at hpl
  | some cur =>
    simp only [postLeak, htl] at hpl
    simp only [SM.GameState.afterCorr, SM.GameState.leak, postLeak, htl, SM.maxOpt]
    cases tL with | none => rfl | some l => simp only [ltOpt, decide_eq_true_eq] at hpl ⊢; omega

theorem leComp_rootBucketGen
    [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t t0 : ℕ) (pl : Bool)
    (ik0 : I) (σv0 : Option Sig) (σ0 : Sig) (hP : PRNGBucketState T Sig K I)
    (sp : PRFPRNG.GameState Sig I K) (hL : LocalBucketState T Sig K I)
    (hΔ : 2 ≤ Δbucket) (htH : healEpoch tL ≤ t) (ht0 : t0 < qep + 1) (hb : sp.b = true)
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t') (htab : sp.table = hL.fTable t)
    (hpl_cr : hP.corrRoot.isSome = true → pl = true)
    (hσ_res : ∀ s, resolveCorrRoot hP (t0 - 1) σv0 = some s → s = σ0)
    (hge_t_some : t < t0 → σv0 = some σ0)
    (hgt_t_mode : t < t0 → pl = true ∨
      (t0 = t + 1 ∧ (partyPar (Party.senderOf (t + 1)) == par) = false))
    (hσ_sp : t0 ≤ t → (pl = false ∨ resolveCorrRoot hP (t0 - 1) σv0 = none) →
      hP.corrRoot = none ∧ sp.σ = σ0) :
    AuthL11.LeComp (fun rP rL =>
        rP.1.1 = none ∨
        ∃ σP σL k, rP.1.1 = some (σP, k) ∧ rL.1 = (σL, k) ∧ (∀ s, σP = some s → s = σL) ∧
          (t ≤ t0 → σP = some σL) ∧
          (pl = false → rP.1.2.corrRoot = none ∧
            (t0 < t → σP = (if t0 < healEpoch tL then some σL else none) ∧ rP.2.σ = σL)) ∧
          (pl = true → σP = some σL ∧ (rP.1.2.corrRoot = hP.corrRoot ∨
            (hP.corrRoot = none ∧ rP.1.2.corrRoot = some (t0 - 1, σ0)))) ∧
          rP.2.b = true ∧ rP.1.2.cache = hP.cache ∧ rP.1.2.lc = hP.lc ∧
          rL.2.cache = hL.cache ∧ rL.2.lc = hL.lc ∧
          (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧
          rP.2.table = rL.2.fTable t)
      ((simulateQ (AuthL11.pImpl prng)
        ((rootPRNGBucketHybrid (T := T) prng Δbucket tL par t t0 pl ik0 σv0).run hP)).run sp)
      (simulateQ AuthL11.lImpl
        ((rootLocalBucket (T := T) prng Δbucket qep tL par t0 pl ik0 σ0).run hL)) := by
  unfold rootPRNGBucketHybrid rootLocalBucket
  rcases sp with ⟨σ_sp, b_sp, corr_sp, prng_sp, prf_sp, table_sp⟩
  dsimp only at hb htab hσ_sp; subst hb
  have hnot_qep_lt : ¬ (qep + 1 < t0) := by omega
  by_cases ht_lt : t < t0
  · have hσv0 : σv0 = some σ0 := hge_t_some ht_lt
    subst hσv0
    have hres_eq : resolveCorrRoot hP (t0 - 1) (some σ0) = some σ0 := rfl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, ht_lt, hnot_qep_lt,
      decide_false, Bool.or_false, ↓reduceIte, hres_eq]
    rcases hgt_t_mode ht_lt with rfl | ⟨ht0_eq, hpar_f⟩
    · simp only [StateT.run_pure, simulateQ_pure]
      exact AuthL11.LeComp.pure (Or.inr ⟨some (prng.up σ0 ik0).1, (prng.up σ0 ik0).1,
        (prng.up σ0 ik0).2, rfl, rfl, (fun _ h => Option.some.inj h ▸ rfl),
        (fun _ => rfl), (by intro h; cases h), (fun _ => ⟨rfl, Or.inl rfl⟩),
        rfl, rfl, rfl, rfl, rfl, hft, htab⟩)
    · subst ht0_eq
      cases pl
      · have hcr_none : hP.corrRoot = none :=
          Option.not_isSome_iff_eq_none.mp fun hcr => by cases hpl_cr hcr
        have his_tH : (tL.isSome && decide (t + 1 = healEpoch tL)) = false := by
          simp [show t + 1 ≠ healEpoch tL by omega]
        have hin_f : inStage2BucketGen Δbucket tL par (t + 1) = false := by
          simp [inStage2BucketGen, hpar_f]
        simp only [Bool.false_eq_true, his_tH, hin_f, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact AuthL11.LeComp.pure (Or.inr ⟨some (prng.up σ0 ik0).1, (prng.up σ0 ik0).1,
          (prng.up σ0 ik0).2, rfl, rfl, (fun _ h => Option.some.inj h ▸ rfl),
          (fun _ => rfl), (fun _ => ⟨hcr_none, fun h => by omega⟩), (by intro h; cases h),
          rfl, rfl, rfl, rfl, rfl, hft, htab⟩)
      · simp only [StateT.run_pure, simulateQ_pure]
        exact AuthL11.LeComp.pure (Or.inr ⟨some (prng.up σ0 ik0).1, (prng.up σ0 ik0).1,
          (prng.up σ0 ik0).2, rfl, rfl, (fun _ h => Option.some.inj h ▸ rfl),
          (fun _ => rfl), (by intro h; cases h), (fun _ => ⟨rfl, Or.inl rfl⟩),
          rfl, rfl, rfl, rfl, rfl, hft, htab⟩)
  · have ht0_le : t0 ≤ t := Nat.le_of_not_lt ht_lt
    simp only [StateT.run_bind, StateT.run_get, pure_bind, ht_lt, hnot_qep_lt,
      decide_false, Bool.or_false, ↓reduceIte]
    cases pl
    · obtain ⟨hcr_none, hσ0⟩ := hσ_sp ht0_le (Or.inl rfl); subst hσ0
      simp only [hcr_none, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases ht0_eq : t0 = t
      · subst ht0_eq
        simp only [↓reduceIte]
        by_cases his_tH : (tL.isSome && decide (t0 = healEpoch tL)) = true
        · simp only [his_tH, ↓reduceIte, StateT.run_bind, simulateQ_bind,
            simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_challPrngQuery,
            AuthL11.run_challPrngImpl_none, AuthL11.simulateQ_lImpl_run_lift_sampleT, bind_assoc]
          refine AuthL11.LeComp.sample_bind ($ᵗ I) fun ir _ => ?_
          cases prf_sp
          · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
            refine AuthL11.LeComp.sample_bind ($ᵗ K) fun kOut _ => ?_
            simp only [pure_bind, StateT.run_bind, simulateQ_bind, simulateQ_pImpl_liftPBucket,
              AuthL11.simulateQ_pImpl_corrQuery, AuthL11.run_corrImpl, bind_assoc,
              Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
            exact AuthL11.LeComp.pure (Or.inr ⟨some (prng.up σ_sp ir).1, (prng.up σ_sp ir).1, kOut,
              rfl, rfl, (fun _ h => Option.some.inj h ▸ rfl), (fun _ => rfl),
              (fun _ => ⟨hcr_none, fun h => by omega⟩), (by intro h; cases h),
              rfl, rfl, rfl, rfl, rfl, hft, htab⟩)
          · simp only [↓reduceIte, pure_bind, StateT.run_pure, simulateQ_pure]
            exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · simp only [his_tH, Bool.false_eq_true, ↓reduceIte]
          by_cases hin : inStage2BucketGen Δbucket tL par t0 = true
          · simp only [hin, ↓reduceIte, StateT.run_bind, simulateQ_bind,
              simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_challPrfQuery, bind_assoc]
            refine (leComp_challPrf_lookupLocalBucketF prng t0 ik0
              { σ := σ_sp, b := true, corr := corr_sp, prng := prng_sp, prf := prf_sp, table := table_sp }
              hL rfl htab).bind ?_
            rintro ⟨res_prf, sp1⟩ ⟨kL, hL1⟩ hprf
            rcases hprf with hnone | ⟨hres_eq, hcL1, hlcL1, hσ1, hb1, hft1, htab1⟩
            · dsimp only at hnone; subst hnone
              simp only [pure_bind, StateT.run_pure, simulateQ_pure]
              exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
            · dsimp only at hres_eq; subst hres_eq
              simp only [pure_bind, StateT.run_pure, simulateQ_pure]
              exact AuthL11.LeComp.pure (Or.inr ⟨some (prng.up σ_sp ik0).1, (prng.up σ_sp ik0).1, kL,
                rfl, rfl, (fun _ h => Option.some.inj h ▸ rfl), (fun _ => rfl),
                (fun _ => ⟨hcr_none, fun h => by omega⟩), (by intro h; cases h),
                hb1, rfl, rfl, hcL1, hlcL1,
                fun t' ht' => (hft t' ht').trans (hft1 t' ht').symm, htab1⟩)
          · simp only [hin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind,
              simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_processQuery,
              AuthL11.run_processImpl_some, bind_assoc]
            cases prf_sp
            · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
                StateT.run_bind, simulateQ_bind, simulateQ_pImpl_liftPBucket,
                AuthL11.simulateQ_pImpl_corrQuery, AuthL11.run_corrImpl, bind_assoc,
                simulateQ_pure]
              exact AuthL11.LeComp.pure (Or.inr ⟨some (prng.up σ_sp ik0).1, (prng.up σ_sp ik0).1,
                (prng.up σ_sp ik0).2, rfl, rfl, (fun _ h => Option.some.inj h ▸ rfl),
                (fun _ => rfl), (fun _ => ⟨hcr_none, fun h => by omega⟩), (by intro h; cases h),
                rfl, rfl, rfl, rfl, rfl, hft, htab⟩)
            · simp only [↓reduceIte, pure_bind, StateT.run_pure, simulateQ_pure]
              exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      · have ht0_lt : t0 < t := Nat.lt_of_le_of_ne ht0_le ht0_eq
        simp only [ht0_eq, ↓reduceIte]
        by_cases hge_tH : (!(t0 < healEpoch tL)) = true
        · have hnot_lt_tH : ¬ (t0 < healEpoch tL) := by simpa using hge_tH
          simp only [hge_tH, ↓reduceIte]
          by_cases his_tH : (tL.isSome && decide (t0 = healEpoch tL)) = true
          · simp only [his_tH, ↓reduceIte, StateT.run_bind, simulateQ_bind,
              simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_processQuery,
              AuthL11.run_processImpl_none, bind_assoc]
            cases prf_sp
            · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
                AuthL11.simulateQ_lImpl_run_lift_sampleT, bind_assoc]
              refine AuthL11.LeComp.sample_bind ($ᵗ I) fun ir _ => ?_
              simp only [pure_bind, StateT.run_bind, simulateQ_bind,
                AuthL11.simulateQ_pImpl_run_lift_sampleT, bind_assoc]
              refine AuthL11.LeComp.sample_bind ($ᵗ K) fun kRand _ => ?_
              simp only [StateT.run_pure, simulateQ_pure]
              exact AuthL11.LeComp.pure (Or.inr ⟨none, (prng.up σ_sp ir).1, kRand, rfl, rfl,
                (fun _ h => by cases h), (fun h => by omega),
                (fun _ => ⟨hcr_none, fun _ => ⟨by simp [hnot_lt_tH], rfl⟩⟩),
                (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, hft, htab⟩)
            · simp only [↓reduceIte, pure_bind, StateT.run_pure, simulateQ_pure]
              exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
          · simp only [his_tH, Bool.false_eq_true, ↓reduceIte]
            by_cases hin : inStage2BucketGen Δbucket tL par t0 = true
            · simp only [hin, ↓reduceIte, StateT.run_bind, simulateQ_bind,
                simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_processQuery,
                AuthL11.run_processImpl_some, bind_assoc]
              cases prf_sp
              · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
                  StateT.run_bind, simulateQ_bind]
                refine (leComp_lookupBucketF_ne prng t t0 ik0 hP
                  { σ := (prng.up σ_sp ik0).1, b := true, corr := corr_sp, prng := prng_sp,
                    prf := false, table := table_sp } hL hft ht0_eq).bind ?_
                rintro ⟨⟨kP, hP1⟩, sp1⟩ ⟨kL, hL1⟩ ⟨hk, hsp1, hcP1, hcr1, hlcP1, hcL1, hlcL1, hft1, htab1⟩
                subst hk hsp1; simp only [StateT.run_pure, simulateQ_pure]
                exact AuthL11.LeComp.pure (Or.inr ⟨none, (prng.up σ_sp ik0).1, kP, rfl, rfl,
                  (fun _ h => by cases h), (fun h => by omega),
                  (fun _ => ⟨hcr1.trans hcr_none, fun _ => ⟨by simp [hnot_lt_tH], rfl⟩⟩),
                  (by intro h; cases h), rfl, hcP1, hlcP1, hcL1, hlcL1, hft1, by rw [htab1, ← htab]⟩)
              · simp only [↓reduceIte, pure_bind, StateT.run_pure, simulateQ_pure]
                exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
            · simp only [hin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind,
                simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_processQuery,
                AuthL11.run_processImpl_some, bind_assoc]
              cases prf_sp
              · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure]
                exact AuthL11.LeComp.pure (Or.inr ⟨none, (prng.up σ_sp ik0).1, (prng.up σ_sp ik0).2,
                  rfl, rfl, (fun _ h => by cases h), (fun h => by omega),
                  (fun _ => ⟨hcr_none, fun _ => ⟨by simp [hnot_lt_tH], rfl⟩⟩),
                  (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, hft, htab⟩)
              · simp only [↓reduceIte, pure_bind, StateT.run_pure, simulateQ_pure]
                exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · have hlt_tH : t0 < healEpoch tL := by simp at hge_tH; exact hge_tH
          have his_tH : (tL.isSome && decide (t0 = healEpoch tL)) = false := by simp [Nat.ne_of_lt hlt_tH]
          have hin_false : inStage2BucketGen Δbucket tL par t0 = false := by
            cases tL with
            | none => simp [healEpoch] at hlt_tH
            | some l => simp [healEpoch] at hlt_tH; simp [inStage2BucketGen, lastLeakGuessAdmissible]; omega
          simp only [hge_tH, his_tH, hin_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            simulateQ_bind, simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_processQuery,
            AuthL11.run_processImpl_some, bind_assoc]
          cases prf_sp
          · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, StateT.run_bind,
              simulateQ_bind, simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_corrQuery,
              AuthL11.run_corrImpl, bind_assoc, simulateQ_pure, StateT.run_pure]
            exact AuthL11.LeComp.pure (Or.inr ⟨some (prng.up σ_sp ik0).1, (prng.up σ_sp ik0).1,
              (prng.up σ_sp ik0).2, rfl, rfl, (fun _ h => Option.some.inj h ▸ rfl), (fun h => by omega),
              (fun _ => ⟨hcr_none, fun _ => ⟨by simp [hlt_tH], rfl⟩⟩), (by intro h; cases h),
              rfl, rfl, rfl, rfl, rfl, hft, htab⟩)
          · simp only [↓reduceIte, pure_bind, StateT.run_pure, simulateQ_pure]
            exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · simp only [Bool.true_or, ↓reduceIte]
      cases hres : resolveCorrRoot hP (t0 - 1) σv0 with
      | some σ =>
        have hσ_eq : σ = σ0 := hσ_res σ hres; subst hσ_eq
        simp only [StateT.run_pure, simulateQ_pure]
        exact AuthL11.LeComp.pure (Or.inr ⟨some (prng.up σ ik0).1, (prng.up σ ik0).1,
          (prng.up σ ik0).2, rfl, rfl, (fun _ h => Option.some.inj h ▸ rfl), (fun _ => rfl),
          (by intro h; cases h), (fun _ => ⟨rfl, Or.inl rfl⟩), rfl, rfl, rfl, rfl, rfl, hft, htab⟩)
      | none =>
        obtain ⟨hcr_none, hσ0⟩ := hσ_sp ht0_le (Or.inr hres); subst hσ0
        simp only [StateT.run_bind, simulateQ_bind, simulateQ_pImpl_liftPBucket,
          AuthL11.simulateQ_pImpl_corrQuery, AuthL11.run_corrImpl, bind_assoc]
        cases prf_sp
        · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, StateT.run_bind,
            StateT.run_modify, StateT.run_pure, simulateQ_pure]
          exact AuthL11.LeComp.pure (Or.inr ⟨some (prng.up σ_sp ik0).1, (prng.up σ_sp ik0).1,
            (prng.up σ_sp ik0).2, rfl, rfl, (fun _ h => Option.some.inj h ▸ rfl), (fun _ => rfl),
            (by intro h; cases h), (fun _ => ⟨rfl, Or.inr ⟨hcr_none, rfl⟩⟩),
            rfl, rfl, rfl, rfl, rfl, hft, htab⟩)
        · simp only [↓reduceIte, pure_bind, StateT.run_pure, simulateQ_pure]
          exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl

private def StartSendPostBucketGen
    (fs : FSAEADScheme K SS RS (Header T) M E) (t : ℕ) (tL : Option ℕ) (pl : Bool) (e : ℕ)
    (σ0 : Sig) (hP : PRNGBucketState T Sig K I) (hL : LocalBucketState T Sig K I)
    (rP : (Option (Γ × T × Option Sig × SS) × PRNGBucketState T Sig K I) ×
      PRFPRNG.GameState Sig I K)
    (rL : Option (Γ × T × Sig × SS) × LocalBucketState T Sig K I) : Prop :=
  rP.1.1 = none ∨
  ∃ γ' T' σP σL k,
    rP.1.1 = some (γ', T', σP, fs.initSender k) ∧ rL.1 = some (γ', T', σL, fs.initSender k) ∧
    (∀ s, σP = some s → s = σL) ∧
    (t ≤ e + 1 → σP = some σL) ∧
    (pl = false → rP.1.2.corrRoot = none ∧
      (e + 1 < t → σP = (if e + 1 < healEpoch tL then some σL else none) ∧ rP.2.σ = σL)) ∧
    (pl = true → σP = some σL ∧ (rP.1.2.corrRoot = hP.corrRoot ∨
      (hP.corrRoot = none ∧ rP.1.2.corrRoot = some (e, σ0)))) ∧
    rP.2.b = true ∧ (∀ t', RelCacheBucket (rP.1.2.cache t') (rL.2.cache t')) ∧
    rP.1.2.cache (e + 1) = some (T', σP, k) ∧ (∀ t', t' ≠ e + 1 → rP.1.2.cache t' = hP.cache t') ∧
    rL.2.cache (e + 1) = some (T', σL, k) ∧ (∀ t', t' ≠ e + 1 → rL.2.cache t' = hL.cache t') ∧
    rP.1.2.lc = (if pl && hP.lc.isNone && decide (healEpoch tL < e + 1) then some e else hP.lc) ∧
    rL.2.lc = (if pl && hL.lc.isNone && decide (healEpoch tL < e + 1) then some e else hL.lc) ∧
    (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧ rP.2.table = rL.2.fTable t

private theorem leComp_startSendBucketGen
    [DecidableEq T] [DecidableEq I] [SampleableType KR] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {e : ℕ} {P : Party}
    {gP : SM.GameState (VP Γ T (Option Sig) SS RS) M (Header T × E)}
    {gL : SM.GameState (VP Γ T Sig SS RS) M (Header T × E)}
    {vpP : VP Γ T (Option Sig) SS RS} {vpL : VP Γ T Sig SS RS} {r_coins : Option CCoins}
    {hP : PRNGBucketState T Sig K I} {sp : PRFPRNG.GameState Sig I K}
    {hL : LocalBucketState T Sig K I}
    (htH : healEpoch tL ≤ t)
    (hg_pl : postLeak tL gP = postLeak tL gL) (hvp : RelVPBucket e P vpP vpL)
    (hcache : ∀ t', RelCacheBucket (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t')
    (htab : sp.table = hL.fTable t) (hb : sp.b = true) (he_lt : e + 1 < qep + 1)
    (hpl_cr : hP.corrRoot.isSome = true → postLeak tL gL = true)
    (hσ_res : ∀ s, resolveCorrRoot hP e vpP.root = some s → s = vpL.root)
    (hge_t_some : t < e + 1 → vpP.root = some vpL.root)
    (hgt_t_mode : t < e + 1 → postLeak tL gL = true ∨
      (e + 1 = t + 1 ∧ (partyPar (Party.senderOf (t + 1)) == par) = false))
    (hσ_sp : e + 1 ≤ t → (postLeak tL gL = false ∨ resolveCorrRoot hP e vpP.root = none) →
      hP.corrRoot = none ∧ sp.σ = vpL.root) :
    AuthL11.LeComp (StartSendPostBucketGen fs t tL (postLeak tL gL) e vpL.root hP hL)
      ((simulateQ (AuthL11.pImpl prng)
        (((hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t).startSend
          gP P (e + 1) vpP.γ vpP.root r_coins).run hP)).run sp)
      (simulateQ AuthL11.lImpl
        (((hooksLocalBucket cka prng fs Δcka qep tL par).startSend
          gL P (e + 1) vpL.γ vpL.root r_coins).run hL)) := by
  let hP0 : PRNGBucketState T Sig K I :=
    if postLeak tL gL && hP.lc.isNone && decide (healEpoch tL < e + 1) then { hP with lc := some e }
    else hP
  let hL0 : LocalBucketState T Sig K I :=
    if postLeak tL gL && hL.lc.isNone && decide (healEpoch tL < e + 1) then { hL with lc := some e }
    else hL
  have hcP0 : hP0.cache = hP.cache := by dsimp only [hP0]; split_ifs <;> rfl
  have hcr0 : hP0.corrRoot = hP.corrRoot := by dsimp only [hP0]; split_ifs <;> rfl
  have hft0 : ∀ t', t' ≠ t → hP0.fTable t' = hL0.fTable t' := by
    intro t' ht'; dsimp only [hP0, hL0]; split_ifs <;> exact hft t' ht'
  have htab0 : sp.table = hL0.fTable t := by dsimp only [hL0]; split_ifs <;> exact htab
  have hcL0 : hL0.cache = hL.cache := by dsimp only [hL0]; split_ifs <;> rfl
  have hres0 : resolveCorrRoot hP0 = resolveCorrRoot hP := by
    funext ep sv; simp [resolveCorrRoot, hcr0]
  have hlcP0 : hP0.lc = (if postLeak tL gL && hP.lc.isNone && decide (healEpoch tL < e + 1) then
      some e else hP.lc) := by dsimp only [hP0]; split_ifs <;> rfl
  have hlcL0 : hL0.lc = (if postLeak tL gL && hL.lc.isNone && decide (healEpoch tL < e + 1) then
      some e else hL.lc) := by dsimp only [hL0]; split_ifs <;> rfl
  have hbody : ∀ (coins : CCoins),
      AuthL11.LeComp (StartSendPostBucketGen fs t tL (postLeak tL gL) e vpL.root hP hL)
        ((simulateQ (AuthL11.pImpl prng)
          ((do
            let c := cka.send vpP.γ coins
            match ← rootPRNGBucketHybrid prng (3 + Δcka) tL par t (e + 1)
                (postLeak tL gL) c.2.2 vpP.root with
            | none => return none
            | some (σ', kVal) =>
              modify fun s : PRNGBucketState T Sig K I =>
                { s with cache := Function.update s.cache (e + 1) (some (c.2.1, σ', kVal)) }
              return some (c.1, c.2.1, σ', fs.initSender kVal)).run hP0)).run sp)
        (simulateQ AuthL11.lImpl
          ((do
            let c := cka.send vpL.γ coins
            let (σ', kVal) ← rootLocalBucket prng (3 + Δcka) qep tL par (e + 1)
              (postLeak tL gL) c.2.2 vpL.root
            modify fun s : LocalBucketState T Sig K I =>
              { s with cache := Function.update s.cache (e + 1) (some (c.2.1, σ', kVal)) }
            return some (c.1, c.2.1, σ', fs.initSender kVal)).run hL0)) := by
    intro coins
    rw [hvp.γ_eq]; simp only [StateT.run_bind, simulateQ_bind]
    refine (leComp_rootBucketGen prng (3 + Δcka) qep tL par t (e + 1) (postLeak tL gL)
      (cka.send vpL.γ coins).2.2 vpP.root vpL.root hP0 sp hL0 (by omega) htH he_lt hb hft0 htab0
      (fun h => hpl_cr (hcr0 ▸ h)) (fun s hs => hσ_res s (hres0 ▸ hs))
      hge_t_some hgt_t_mode
      (fun hle h => by obtain ⟨h1, h2⟩ := hσ_sp hle (hres0 ▸ h); exact ⟨hcr0.trans h1, h2⟩)).bind ?_
    rintro ⟨⟨res_root, hP1⟩, sp1⟩ ⟨⟨σL, kL⟩, hL1⟩ hroot
    rcases hroot with hnone | ⟨σP, σL', k, hres_P, hres_L, hσ_rel, hge_some, hpl_f, hpl_t,
      hb1, hcP1, hlcP1, hcL1, hlcL1, hft1, htab1⟩
    · dsimp only at hnone; subst hnone
      simp only [StateT.run_pure, simulateQ_pure]
      exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · dsimp only at hres_P hres_L; cases hres_L; subst hres_P
      simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure]
      refine AuthL11.LeComp.pure (Or.inr ⟨(cka.send vpL.γ coins).1, (cka.send vpL.γ coins).2.1,
        σP, σL, kL, rfl, rfl, hσ_rel, hge_some, hpl_f,
        (fun hpl => ⟨(hpl_t hpl).1, by rw [hcr0] at hpl_t; exact (hpl_t hpl).2⟩),
        hb1, ?_, by simp, ?_, by simp, ?_, hlcP1.trans hlcP0, hlcL1.trans hlcL0, hft1, htab1⟩)
      · intro t'; dsimp only
        by_cases ht' : t' = e + 1
        · subst ht'; simp only [Function.update_self]; exact Or.inr ⟨_, σP, σL, kL, rfl, rfl, hσ_rel⟩
        · rw [Function.update_of_ne ht', Function.update_of_ne ht', hcP1, hcL1, hcP0, hcL0]
          exact hcache t'
      · intro t' ht'; dsimp only; rw [Function.update_of_ne ht', hcP1, hcP0]
      · intro t' ht'; dsimp only; rw [Function.update_of_ne ht', hcL1, hcL0]
  have hrunP : ∀ {α} (k : HM (PRFPRNG.spec Sig I K) (PRNGBucketState T Sig K I) α),
      ((do
        if (postLeak tL gL && hP.lc.isNone && decide (healEpoch tL < e + 1)) = true then
          modify fun s : PRNGBucketState T Sig K I => { s with lc := some ((e + 1) - 1) }
        k).run hP) = k.run hP0 := by
    intro α k; dsimp only [hP0]
    split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, Nat.add_sub_cancel]
  have hrunL : ∀ {α} (k : HM AuthL11.nilSpec (LocalBucketState T Sig K I) α),
      ((do
        if (postLeak tL gL && hL.lc.isNone && decide (healEpoch tL < e + 1)) = true then
          modify fun s : LocalBucketState T Sig K I => { s with lc := some ((e + 1) - 1) }
        k).run hL) = k.run hL0 := by
    intro α k; dsimp only [hL0]
    split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, Nat.add_sub_cancel]
  cases r_coins with
  | some coins =>
    unfold hooksPRNGBucketHybrid hooksPRNGBucketHybridGen hooksLocalBucket; dsimp only
    simp only [hg_pl, StateT.run_bind, StateT.run_get, pure_bind]
    rw [hrunP, hrunL]
    exact hbody coins
  | none =>
    unfold hooksPRNGBucketHybrid hooksPRNGBucketHybridGen hooksLocalBucket; dsimp only
    simp only [hg_pl, StateT.run_bind, StateT.run_get, pure_bind]
    rw [hrunP, hrunL, StateT.run_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind,
      simulateQ_bind, AuthL11.simulateQ_pImpl_run_lift_sampleT,
      AuthL11.simulateQ_lImpl_run_lift_sampleT, bind_assoc, bind_assoc]
    refine AuthL11.LeComp.sample_bind ($ᵗ CCoins) fun coins _ => ?_
    simp only [pure_bind]; exact hbody coins

@[expose] def VSendRelBucketGen (t : ℕ) (tL : Option ℕ) (pl : Bool) (e : ℕ) (P : Party)
    (vpP : VP Γ T (Option Sig) SS RS) (vpL : VP Γ T Sig SS RS)
    (hP : PRNGBucketState T Sig K I) (sp : PRFPRNG.GameState Sig I K)
    (hL : LocalBucketState T Sig K I)
    (rP : (Option (VP Γ T (Option Sig) SS RS × (Header T × E)) × PRNGBucketState T Sig K I) ×
      PRFPRNG.GameState Sig I K)
    (rL : Option (VP Γ T Sig SS RS × (Header T × E)) × LocalBucketState T Sig K I) : Prop :=
  let e' := if P.sendsIn (e + 1) then e + 1 else e
  rP.1.1 = none ∨
  ∃ vpP' vpL' c,
    rP.1.1 = some (vpP', c) ∧ rL.1 = some (vpL', c) ∧ c.1 = (e', vpL'.curCkaMsg) ∧
    RelVPBucket e' P vpP' vpL' ∧ (∀ t', RelCacheBucket (rP.1.2.cache t') (rL.2.cache t')) ∧
    rP.2.b = true ∧ (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧
    rP.2.table = rL.2.fTable t ∧
    (P.sendsIn (e + 1) = true →
      (t ≤ e + 1 → vpP'.root = some vpL'.root) ∧
      (pl = false → rP.1.2.corrRoot = none ∧
        (e + 1 < t → vpP'.root = (if e + 1 < healEpoch tL then some vpL'.root else none) ∧
          rP.2.σ = vpL'.root)) ∧
      (pl = true → vpP'.root = some vpL'.root ∧
        (rP.1.2.corrRoot = hP.corrRoot ∨
          (hP.corrRoot = none ∧ rP.1.2.corrRoot = some (e, vpL.root)))) ∧
      (∃ T' k, vpL'.curCkaMsg = some T' ∧
        rP.1.2.cache (e + 1) = some (T', vpP'.root, k) ∧
        rL.2.cache (e + 1) = some (T', vpL'.root, k)) ∧
      (∀ t', t' ≠ e + 1 → rP.1.2.cache t' = hP.cache t') ∧
      (∀ t', t' ≠ e + 1 → rL.2.cache t' = hL.cache t') ∧
      rP.1.2.lc = (if pl && hP.lc.isNone && decide (healEpoch tL < e + 1) then some e else hP.lc) ∧
      rL.2.lc = (if pl && hL.lc.isNone && decide (healEpoch tL < e + 1) then some e else hL.lc)) ∧
    (P.sendsIn (e + 1) = false →
      rP.1.2 = hP ∧ rP.2 = sp ∧ rL.2 = hL ∧
      vpP'.root = vpP.root ∧ vpL'.root = vpL.root ∧ vpL'.curCkaMsg = vpL.curCkaMsg)

theorem leComp_vSendBucketGen
    [DecidableEq T] [DecidableEq I] [Inhabited E]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {e : ℕ} {P : Party}
    {gP : SM.GameState (VP Γ T (Option Sig) SS RS) M (Header T × E)}
    {gL : SM.GameState (VP Γ T Sig SS RS) M (Header T × E)}
    {vpP : VP Γ T (Option Sig) SS RS} {vpL : VP Γ T Sig SS RS} {m : M} {r_coins : Option CCoins}
    {hP : PRNGBucketState T Sig K I} {sp : PRFPRNG.GameState Sig I K}
    {hL : LocalBucketState T Sig K I}
    (htH : healEpoch tL ≤ t)
    (hg_pl : postLeak tL gP = postLeak tL gL) (hvp : RelVPBucket e P vpP vpL)
    (hcache : ∀ t', RelCacheBucket (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t')
    (htab : sp.table = hL.fTable t) (hb : sp.b = true)
    (he_lt : P.sendsIn (e + 1) = true → e + 1 < qep + 1)
    (hpl_cr : P.sendsIn (e + 1) = true → hP.corrRoot.isSome = true → postLeak tL gL = true)
    (hσ_res : P.sendsIn (e + 1) = true →
      ∀ s, resolveCorrRoot hP e vpP.root = some s → s = vpL.root)
    (hge_t_some : P.sendsIn (e + 1) = true → t < e + 1 → vpP.root = some vpL.root)
    (hgt_t_mode : P.sendsIn (e + 1) = true → t < e + 1 → postLeak tL gL = true ∨
      (e + 1 = t + 1 ∧ (partyPar (Party.senderOf (t + 1)) == par) = false))
    (hσ_sp : P.sendsIn (e + 1) = true → e + 1 ≤ t →
      (postLeak tL gL = false ∨ resolveCorrRoot hP e vpP.root = none) →
      hP.corrRoot = none ∧ sp.σ = vpL.root) :
    AuthL11.LeComp (VSendRelBucketGen t tL (postLeak tL gL) e P vpP vpL hP sp hL)
      ((simulateQ (AuthL11.pImpl prng)
        ((vSend (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t)
          gP P vpP m none r_coins).run hP)).run sp)
      (simulateQ AuthL11.lImpl
        ((vSend (hooksLocalBucket cka prng fs Δcka qep tL par)
          gL P vpL m none r_coins).run hL)) := by
  unfold vSend
  rw [hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L]
  by_cases hsends : P.sendsIn (e + 1) = true
  · simp only [hsends, ↓reduceIte, StateT.run_bind, simulateQ_bind]
    refine (leComp_startSendBucketGen cka prng fs Δcka qep tL par t htH hg_pl hvp hcache hft htab hb
      (he_lt hsends) (hpl_cr hsends) (hσ_res hsends) (hge_t_some hsends)
      (hgt_t_mode hsends) (hσ_sp hsends)).bind ?_
    rintro ⟨⟨res_ssP, hP1⟩, sp1⟩ ⟨res_ssL, hL1⟩ hss
    rcases hss with hnone | ⟨γ', T', σP, σL, k, hP_eq, hL_eq, hσ_rel, hge_some, hpl_f, hpl_t, hb1,
      hc_rel, hcP_self, hcP_other, hcL_self, hcL_other, hlcP1, hlcL1, hft1, htab1⟩
    · dsimp only at hnone; subst hnone
      simp only [pure_bind, StateT.run_pure, simulateQ_pure]
      exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · dsimp only at hP_eq hL_eq; subst hP_eq hL_eq
      simp only [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, hooksLocalBucket,
        pure_bind, StateT.run_pure, simulateQ_pure]
      refine AuthL11.LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, (by simp [hsends]), ?_, hc_rel,
        hb1, hft1, htab1, ?_, (fun hns => by rw [hsends] at hns; cases hns)⟩)
      · simp only [hsends, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvp.vR_eq, hσ_rel⟩
      · intro _
        exact ⟨hge_some, hpl_f, hpl_t, ⟨T', k, rfl, hcP_self, hcL_self⟩,
          hcP_other, hcL_other, hlcP1, hlcL1⟩
  · simp only [hsends, Bool.false_eq_true, ↓reduceIte, pure_bind]
    have hns : P.sendsIn (e + 1) = false := Bool.eq_false_iff.mpr hsends
    rcases hvSL : vpL.vS with _ | ss
    · have hvSP : vpP.vS = none := hvp.vS_eq.trans hvSL
      simp only [hvSP, hvp.tcur_P, hvp.tcur_L, hvp.Tcur_eq, StateT.run_pure, simulateQ_pure]
      refine AuthL11.LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, (by simp [hns]), ?_, hcache, hb,
        hft, htab, (fun hs => absurd hs hsends), (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩)
      simp only [hns, Bool.false_eq_true, ↓reduceIte]; exact hvp
    · have hvSP : vpP.vS = some ss := hvp.vS_eq.trans hvSL
      simp only [hvSP, hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, hooksLocalBucket,
        hvp.tcur_P, hvp.tcur_L, hvp.Tcur_eq, pure_bind, StateT.run_pure, simulateQ_pure]
      refine AuthL11.LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, (by simp [hns]), ?_, hcache, hb,
        hft, htab, (fun hs => absurd hs hsends), (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩)
      simp only [hns, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hvp.id_P, rfl, hvp.id_L, rfl, hvp.γ_eq, rfl, rfl, hvp.vR_eq, hvp.root_eq⟩

private theorem inStage2Bucket_gt_healEpoch (Δcka : ℕ) (tL : Option ℕ) (par : Bool) (e : ℕ)
    (hin : inStage2Bucket Δcka tL par (e + 1) = true) : healEpoch tL < e + 1 := by
  cases tL with
  | none => simp [healEpoch]
  | some l => simp [inStage2Bucket, lastLeakGuessAdmissible, healEpoch] at hin ⊢; omega

@[expose] def StartRecvPostBucketGen
    (fs : FSAEADScheme K SS RS (Header T) M E) (t e : ℕ) (tn0 : T)
    (hP : PRNGBucketState T Sig K I) (sp : PRFPRNG.GameState Sig I K)
    (hL : LocalBucketState T Sig K I)
    (rP : (Option (Option (Γ × Option Sig × RS)) × PRNGBucketState T Sig K I) ×
      PRFPRNG.GameState Sig I K)
    (rL : Option (Option (Γ × Sig × RS)) × LocalBucketState T Sig K I) : Prop :=
  rP.1.1 = none ∨
  (rP.1.1 = some none ∧ rL.1 = some none ∧ rP.1.2 = hP ∧ rP.2 = sp ∧ rL.2 = hL) ∨
  ∃ γ' σP σL k,
    rP.1.1 = some (some (γ', σP, fs.initReceiver k)) ∧
    rL.1 = some (some (γ', σL, fs.initReceiver k)) ∧
    (∀ s, σP = some s → s = σL) ∧ rP.2.σ = sp.σ ∧ rP.2.b = true ∧
    rP.1.2.cache = hP.cache ∧ rP.1.2.corrRoot = hP.corrRoot ∧ rP.1.2.lc = hP.lc ∧
    rL.2.cache = hL.cache ∧ rL.2.lc = hL.lc ∧
    (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧ rP.2.table = rL.2.fTable t ∧
    (∀ σp σl kc, hP.cache (e + 1) = some (tn0, σp, kc) → hL.cache (e + 1) = some (tn0, σl, kc) →
      σP = resolveCorrRoot hP (e + 1) σp ∧ σL = σl)

theorem leComp_startRecvBucketForged
    [DecidableEq T] [DecidableEq I] [SampleableType KR] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    {e : ℕ} {P : Party} {tn0 : T}
    {gP : SM.GameState (VP Γ T (Option Sig) SS RS) M (Header T × E)}
    {gL : SM.GameState (VP Γ T Sig SS RS) M (Header T × E)}
    {vpP : VP Γ T (Option Sig) SS RS} {vpL : VP Γ T Sig SS RS}
    {hP : PRNGBucketState T Sig K I} {sp : PRFPRNG.GameState Sig I K}
    {hL : LocalBucketState T Sig K I}
    (hg_pl : postLeak tL gP = postLeak tL gL) (hvp : RelVPBucket e P vpP vpL)
    (hcache : ∀ t', RelCacheBucket (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' ≠ qep + 1 → hP.fTable t' = hL.fTable t')
    (htop : sp.table = hL.fTable (qep + 1)) (hb : sp.b = true) (he_le : e ≤ qep)
    (hpl_cr : hP.corrRoot.isSome = true → postLeak tL gL = true)
    (hcr_cache : ∀ eC σC, hP.corrRoot = some (eC, σC) →
      ∀ Tc σl k, hL.cache eC = some (Tc, σl, k) → σC = σl)
    (hσ_res : postLeak tL gL = true →
      ∀ s, resolveCorrRoot hP e vpP.root = some s → s = vpL.root)
    (hσ_qep : postLeak tL gL = false → e = qep → sp.σ = vpL.root) :
    AuthL11.LeComp (StartRecvPostBucketGen fs (qep + 1) e tn0 hP sp hL)
      ((simulateQ (AuthL11.pImpl prng)
        (((hooksPRNGBucketHybrid cka prng fs Δcka qep tL par (qep + 1)).startRecv
          gP P (e + 1) vpP.γ vpP.root tn0).run hP)).run sp)
      (simulateQ AuthL11.lImpl
        (((hooksLocalBucket cka prng fs Δcka qep tL par).startRecv
          gL P (e + 1) vpL.γ vpL.root tn0).run hL)) := by
  unfold hooksPRNGBucketHybrid hooksPRNGBucketHybridGen hooksLocalBucket; dsimp only
  rw [hvp.γ_eq, hg_pl]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  have hnot_gt : (!(qep + 1 < e + 1)) = true := by simp; omega
  have hoff : (∀ σc kc, hL.cache (e + 1) ≠ some (tn0, σc, kc)) →
      AuthL11.LeComp (StartRecvPostBucketGen fs (qep + 1) e tn0 hP sp hL)
        ((simulateQ (AuthL11.pImpl prng)
          ((if !(qep + 1 < e + 1) &&
                (lastLeakGuessAdmissible (3 + Δcka) tL (e + 1) &&
                  (partyPar (Party.senderOf (e + 1)) == par)) then
              if tL.isSome && decide (e + 1 = healEpoch tL) then pure none
              else if (postLeak tL gL || hP.corrRoot.isSome || decide (qep + 1 < e + 1)) then
                match resolveCorrRoot hP ((e + 1) - 1) vpP.root with
                | none => pure none
                | some σ =>
                  let kk := cka.receive vpL.γ tn0
                  let p := prng.up σ kk.2
                  pure (some (some (kk.1, some p.1, fs.initReceiver p.2)))
              else if e + 1 = qep + 1 then do
                let kk := cka.receive vpL.γ tn0
                match ← liftPBucket
                    (PRFPRNG.challPrfQuery (State := Sig) (Input := I) (Output := K) kk.2) with
                | none => pure none
                | some (σOut, kOut) => pure (some (some (kk.1, some σOut, fs.initReceiver kOut)))
              else if !(e + 1 < healEpoch tL) then do
                let kk := cka.receive vpL.γ tn0
                let kOut ← lookupPRNGBucketF (e + 1) kk.2
                pure (some (some (kk.1, none, fs.initReceiver kOut)))
              else pure (some none)
            else pure (some none)).run hP)).run sp)
        (simulateQ AuthL11.lImpl
          ((if !(qep + 1 < e + 1) && inStage2Bucket Δcka tL par (e + 1) then
              if tL.isSome && decide (e + 1 = healEpoch tL) then pure none
              else if postLeak tL gL then
                let kk := cka.receive vpL.γ tn0
                let p := prng.up vpL.root kk.2
                pure (some (some (kk.1, p.1, fs.initReceiver p.2)))
              else do
                let kk := cka.receive vpL.γ tn0
                let k' ← lookupLocalBucketF (e + 1) kk.2
                pure (some (some (kk.1, (prng.up vpL.root kk.2).1, fs.initReceiver k')))
            else pure (some none)).run hL)) := by
    intro hno_cache
    have hin_eq : (lastLeakGuessAdmissible (3 + Δcka) tL (e + 1) &&
        (partyPar (Party.senderOf (e + 1)) == par)) = inStage2Bucket Δcka tL par (e + 1) := rfl
    rw [hin_eq, hnot_gt, Bool.true_and]
    by_cases hin : inStage2Bucket Δcka tL par (e + 1) = true
    · simp only [hin, ↓reduceIte]
      have hgt_tH : healEpoch tL < e + 1 := inStage2Bucket_gt_healEpoch Δcka tL par e hin
      have his_tH : (tL.isSome && decide (e + 1 = healEpoch tL)) = false := by simp [Nat.ne_of_gt hgt_tH]
      have hge_tH : (!(e + 1 < healEpoch tL)) = true := by simp; omega
      have hnot_gt_dec : decide (qep + 1 < e + 1) = false := by simp; omega
      simp only [his_tH, hnot_gt_dec, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      cases hpl : postLeak tL gL
      · have hcr_false : hP.corrRoot.isSome = false := by
          cases hcr_b : hP.corrRoot.isSome
          · rfl
          · exact (hpl_cr hcr_b).symm.trans hpl
        simp only [hcr_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        by_cases htop_ep : e + 1 = qep + 1
        · have hσ_eq : sp.σ = vpL.root := hσ_qep hpl (by omega)
          simp only [htop_ep, ↓reduceIte, StateT.run_bind, simulateQ_bind,
            simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_challPrfQuery,
            AuthL11.run_challPrfImpl, bind_assoc]
          by_cases hcp : (sp.corr || sp.prng) = true
          · simp only [hcp, ↓reduceIte, pure_bind, StateT.run_pure, simulateQ_pure]
            exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
          · simp only [hcp, Bool.false_eq_true, hb, ↓reduceIte]
            unfold lookupLocalBucketF; simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [htop]
            cases hlk : (hL.fTable (qep + 1)).lookup (cka.receive vpL.γ tn0).2 with
            | some R' =>
              simp only [pure_bind, StateT.run_pure, simulateQ_pure]
              exact AuthL11.LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ tn0).1,
                some (prng.up sp.σ (cka.receive vpL.γ tn0).2).1,
                (prng.up vpL.root (cka.receive vpL.γ tn0).2).1, R', rfl, rfl,
                (fun _ hs => by cases hs; rw [hσ_eq]), rfl, rfl, rfl, rfl, rfl, rfl, rfl, hft, rfl,
                fun _ σl kc _ hc => False.elim (hno_cache σl kc (htop_ep ▸ hc))⟩))
            | none =>
              simp only [bind_assoc, pure_bind, StateT.run_bind, simulateQ_bind, AuthL11.simulateQ_lImpl_run_lift_sampleT]
              refine AuthL11.LeComp.sample_bind ($ᵗ K) fun R' _ => ?_
              simp only [pure_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
              refine AuthL11.LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ tn0).1,
                some (prng.up sp.σ (cka.receive vpL.γ tn0).2).1,
                (prng.up vpL.root (cka.receive vpL.γ tn0).2).1, R', rfl, rfl,
                (fun _ hs => by cases hs; rw [hσ_eq]), rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, by simp,
                fun _ σl kc _ hc => False.elim (hno_cache σl kc (htop_ep ▸ hc))⟩))
              intro t' ht'; simp [ht', hft t' ht']
        · simp only [htop_ep, hge_tH, ↓reduceIte, StateT.run_bind, simulateQ_bind]
          refine (leComp_lookupBucketF_ne prng (qep + 1) (e + 1) (cka.receive vpL.γ tn0).2 hP sp hL
            hft htop_ep).bind ?_
          rintro ⟨⟨kOut, hP1⟩, sp1⟩ ⟨k', hL1⟩ ⟨hk, hsp1, hcP1, hcr1, hlcP1, hcL1, hlcL1, hft1, htop1⟩
          subst hk hsp1; simp only [StateT.run_pure, simulateQ_pure]
          exact AuthL11.LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ tn0).1,
            none, (prng.up vpL.root (cka.receive vpL.γ tn0).2).1, kOut, rfl, rfl,
            (fun _ hs => by cases hs), rfl, hb, hcP1, hcr1, hlcP1, hcL1, hlcL1, hft1,
            by rw [htop1, ← htop], fun _ σl kc _ hc => False.elim (hno_cache σl kc hc)⟩))
      · simp only [Bool.true_or, ↓reduceIte]
        cases hres : resolveCorrRoot hP e vpP.root with
        | none =>
          simp only [StateT.run_pure, simulateQ_pure]; exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        | some σ =>
          have hσ_eq := hσ_res hpl σ hres; subst hσ_eq; simp only [StateT.run_pure, simulateQ_pure]
          exact AuthL11.LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ tn0).1,
            some (prng.up vpL.root (cka.receive vpL.γ tn0).2).1, (prng.up vpL.root (cka.receive vpL.γ tn0).2).1,
            (prng.up vpL.root (cka.receive vpL.γ tn0).2).2, rfl, rfl,
            (fun _ hs => Option.some.inj hs ▸ rfl), rfl, hb, rfl, rfl, rfl, rfl, rfl, hft, htop,
            fun _ σl kc _ hc => False.elim (hno_cache σl kc hc)⟩))
    · simp only [hin, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
      exact AuthL11.LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
  rcases hcache (e + 1) with ⟨hcP, hcL⟩ | ⟨Tc, σp, σl, k, hcP, hcL, hσ_rel⟩
  · conv => arg 2; rw [hcP]
    conv => arg 3; rw [hcL]
    exact hoff (fun σc kc hc => by rw [hcL] at hc; cases hc)
  · conv => arg 2; rw [hcP]
    conv => arg 3; rw [hcL]
    by_cases hTc : Tc = tn0
    · subst hTc
      conv => arg 2; simp only [↓reduceIte, StateT.run_pure, simulateQ_pure]
      conv => arg 3; simp only [↓reduceIte, StateT.run_pure, simulateQ_pure]
      refine AuthL11.LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ Tc).1,
        resolveCorrRoot hP (e + 1) σp, σl, k, rfl, rfl, ?_, rfl, hb, rfl, rfl, rfl, rfl, rfl, hft, htop,
        fun σp' σl' kc hp hl => by rw [hcP] at hp; rw [hcL] at hl; cases hp; cases hl; exact ⟨rfl, rfl⟩⟩))
      intro s hs; cases σp with
      | some s0 => simp only [resolveCorrRoot, Option.some.injEq] at hs; subst s; exact hσ_rel s0 rfl
      | none =>
        cases hcr : hP.corrRoot with
        | none => simp [resolveCorrRoot, hcr] at hs
        | some ec =>
          rcases ec with ⟨eC, σC⟩; simp only [resolveCorrRoot, hcr] at hs
          by_cases heq : (e + 1 == eC) = true
          · simp only [heq, ↓reduceIte, Option.some.injEq] at hs
            have heq' := eq_of_beq heq; subst heq'
            exact hs.symm.trans (hcr_cache (e + 1) σC hcr Tc σl k hcL)
          · simp [heq] at hs
    · conv => arg 2; simp only [hTc, ↓reduceIte]
      conv => arg 3; simp only [hTc, ↓reduceIte]
      exact hoff (fun σc kc hc => by rw [hcL] at hc; cases hc; exact hTc rfl)

theorem leComp_startRecvBucketMain
    [DecidableEq T] [DecidableEq I] [SampleableType KR] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {e : ℕ} {P : Party} {tn0 : T}
    {gP : SM.GameState (VP Γ T (Option Sig) SS RS) M (Header T × E)}
    {gL : SM.GameState (VP Γ T Sig SS RS) M (Header T × E)}
    {vpP : VP Γ T (Option Sig) SS RS} {vpL : VP Γ T Sig SS RS}
    {hP : PRNGBucketState T Sig K I} {sp : PRFPRNG.GameState Sig I K}
    {hL : LocalBucketState T Sig K I}
    (hvp : RelVPBucket e P vpP vpL)
    (hcache : ∀ t', RelCacheBucket (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t')
    (htab : sp.table = hL.fTable t) (hb : sp.b = true)
    (hcr_cache : ∀ eC σC, hP.corrRoot = some (eC, σC) →
      ∀ Tc σl k, hL.cache eC = some (Tc, σl, k) → σC = σl) :
    AuthL11.LeComp (StartRecvPostBucketGen fs t e tn0 hP sp hL)
      ((simulateQ (AuthL11.pImpl prng)
        (((hooksPRNGBucketMain cka prng fs Δcka qep tL par t).startRecv
          gP P (e + 1) vpP.γ vpP.root tn0).run hP)).run sp)
      (simulateQ AuthL11.lImpl
        (((hooksLocalBucketMain cka prng fs Δcka qep tL par).startRecv
          gL P (e + 1) vpL.γ vpL.root tn0).run hL)) := by
  unfold hooksPRNGBucketMain hooksPRNGBucketMainGen hooksLocalBucketMain; dsimp only
  rw [hvp.γ_eq]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  have hoff :
      AuthL11.LeComp (StartRecvPostBucketGen fs t e tn0 hP sp hL)
        ((simulateQ (AuthL11.pImpl prng)
          (StateT.run (if !(qep + 1 < e + 1) && inStage2BucketGen (3 + Δcka) tL par (e + 1) &&
                (tL.isSome && decide (e + 1 = healEpoch tL)) then
              (pure none : HM (PRFPRNG.spec Sig I K) (PRNGBucketState T Sig K I)
                (Option (Option (Γ × Option Sig × RS))))
            else
              pure (some none)) hP)).run sp)
        (simulateQ AuthL11.lImpl
          (StateT.run (if !(qep + 1 < e + 1) && inStage2Bucket Δcka tL par (e + 1) &&
                (tL.isSome && decide (e + 1 = healEpoch tL)) then
              (pure none : HM AuthL11.nilSpec (LocalBucketState T Sig K I)
                (Option (Option (Γ × Sig × RS))))
            else
              pure (some none)) hL)) := by
    change AuthL11.LeComp (StartRecvPostBucketGen fs t e tn0 hP sp hL)
      ((simulateQ (AuthL11.pImpl prng)
        (StateT.run (if !(qep + 1 < e + 1) && inStage2Bucket Δcka tL par (e + 1) &&
              (tL.isSome && decide (e + 1 = healEpoch tL)) then
            (pure none : HM (PRFPRNG.spec Sig I K) (PRNGBucketState T Sig K I)
              (Option (Option (Γ × Option Sig × RS))))
          else
            pure (some none)) hP)).run sp) _
    by_cases hc_abort : (!(qep + 1 < e + 1) && inStage2Bucket Δcka tL par (e + 1) &&
        (tL.isSome && decide (e + 1 = healEpoch tL))) = true
    · simp only [hc_abort, ↓reduceIte, StateT.run_pure, simulateQ_pure]
      exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · simp only [hc_abort, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
      exact AuthL11.LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
  rcases hcache (e + 1) with ⟨hcP, hcL⟩ | ⟨Tc, σp, σl, k, hcP, hcL, hσ_rel⟩
  · conv => arg 2; rw [hcP]
    conv => arg 3; rw [hcL]
    exact hoff
  · conv => arg 2; rw [hcP]
    conv => arg 3; rw [hcL]
    by_cases hTc : Tc = tn0
    · subst hTc
      conv => arg 2; simp only [↓reduceIte, StateT.run_pure, simulateQ_pure]
      conv => arg 3; simp only [↓reduceIte, StateT.run_pure, simulateQ_pure]
      refine AuthL11.LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ Tc).1,
        resolveCorrRoot hP (e + 1) σp, σl, k, rfl, rfl, ?_, rfl, hb, rfl, rfl, rfl, rfl, rfl, hft, htab,
        fun σp' σl' kc hp hl => by rw [hcP] at hp; rw [hcL] at hl; cases hp; cases hl; exact ⟨rfl, rfl⟩⟩))
      intro s hs; cases σp with
      | some s0 => simp only [resolveCorrRoot, Option.some.injEq] at hs; subst s; exact hσ_rel s0 rfl
      | none =>
        cases hcr : hP.corrRoot with
        | none => simp [resolveCorrRoot, hcr] at hs
        | some ec =>
          rcases ec with ⟨eC, σC⟩; simp only [resolveCorrRoot, hcr] at hs
          by_cases heq : (e + 1 == eC) = true
          · simp only [heq, ↓reduceIte, Option.some.injEq] at hs
            have heq' := eq_of_beq heq; subst heq'
            exact hs.symm.trans (hcr_cache (e + 1) σC hcr Tc σl k hcL)
          · simp [heq] at hs
    · conv => arg 2; simp only [hTc, ↓reduceIte]
      conv => arg 3; simp only [hTc, ↓reduceIte]
      exact hoff

@[expose] def VRecvRelBucketGen (t e : ℕ) (P : Party) (c : Header T × E)
    (vpP : VP Γ T (Option Sig) SS RS) (vpL : VP Γ T Sig SS RS)
    (hP : PRNGBucketState T Sig K I) (sp : PRFPRNG.GameState Sig I K)
    (hL : LocalBucketState T Sig K I)
    (rP : (Option (Option (VP Γ T (Option Sig) SS RS × ℕ × ℕ × M)) × PRNGBucketState T Sig K I) ×
      PRFPRNG.GameState Sig I K)
    (rL : Option (Option (VP Γ T Sig SS RS × ℕ × ℕ × M)) × LocalBucketState T Sig K I) : Prop :=
  let t0 := c.1.1
  rP.1.1 = none ∨
  (rP.1.1 = some none ∧ rL.1 = some none ∧
    rP.1.2.cache = hP.cache ∧ rP.1.2.corrRoot = hP.corrRoot ∧ rP.1.2.lc = hP.lc ∧
    rL.2.cache = hL.cache ∧ rL.2.lc = hL.lc ∧ rP.2.b = true ∧ rP.2.σ = sp.σ ∧
    (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧
    rP.2.table = rL.2.fTable t) ∨
  ∃ vpP' vpL' i' m',
    rP.1.1 = some (some (vpP', t0, i', m')) ∧ rL.1 = some (some (vpL', t0, i', m')) ∧
    t0 ≤ e + 1 ∧ P.sendsIn t0 = false ∧ RelVPBucket (max e t0) P vpP' vpL' ∧
    rP.1.2.cache = hP.cache ∧ rP.1.2.corrRoot = hP.corrRoot ∧ rP.1.2.lc = hP.lc ∧
    rL.2.cache = hL.cache ∧ rL.2.lc = hL.lc ∧ rP.2.b = true ∧ rP.2.σ = sp.σ ∧
    (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧
    rP.2.table = rL.2.fTable t ∧
    (t0 ≤ e → vpP'.root = vpP.root ∧ vpL'.root = vpL.root ∧ vpL'.curCkaMsg = vpL.curCkaMsg) ∧
    (t0 = e + 1 → (∃ tn0, c.1.2 = some tn0) ∧
      ∀ tn0 σp σl kc, c.1.2 = some tn0 → hP.cache (e + 1) = some (tn0, σp, kc) →
        hL.cache (e + 1) = some (tn0, σl, kc) →
        vpP'.root = resolveCorrRoot hP (e + 1) σp ∧ vpL'.root = σl)

theorem leComp_vRecvBucketGen
    [DecidableEq T] [DecidableEq I] [SampleableType KR] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (t : ℕ)
    {hkP : Hooks (PRFPRNG.spec Sig I K) (PRNGBucketState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS}
    {hkL : Hooks AuthL11.nilSpec (LocalBucketState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    {e : ℕ} {P : Party}
    {gP : SM.GameState (VP Γ T (Option Sig) SS RS) M (Header T × E)}
    {gL : SM.GameState (VP Γ T Sig SS RS) M (Header T × E)}
    {vpP : VP Γ T (Option Sig) SS RS} {vpL : VP Γ T Sig SS RS}
    {c : Header T × E} {rec : Option (SM.Record M (Header T × E))}
    {hP : PRNGBucketState T Sig K I} {sp : PRFPRNG.GameState Sig I K}
    {hL : LocalBucketState T Sig K I}
    (hfsRecvP : ∀ rs, hkP.fsRecv gP P c.1.1 rs c.1 c.2 rec =
      pure (some (fs.receive rs c.1 c.2)))
    (hfsRecvL : ∀ rs, hkL.fsRecv gL P c.1.1 rs c.1 c.2 rec =
      pure (some (fs.receive rs c.1 c.2)))
    (hvp : RelVPBucket e P vpP vpL)
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t')
    (htab : sp.table = hL.fTable t) (hb : sp.b = true)
    (hstart : ∀ tn0, c.1.1 = e + 1 → c.1.2 = some tn0 →
      AuthL11.LeComp (StartRecvPostBucketGen fs t e tn0 hP sp hL)
        ((simulateQ (AuthL11.pImpl prng)
          ((hkP.startRecv gP P (e + 1) vpP.γ vpP.root tn0).run hP)).run sp)
        (simulateQ AuthL11.lImpl
          ((hkL.startRecv gL P (e + 1) vpL.γ vpL.root tn0).run hL))) :
    AuthL11.LeComp (VRecvRelBucketGen t e P c vpP vpL hP sp hL)
      ((simulateQ (AuthL11.pImpl prng) ((vRecv hkP gP P vpP c rec).run hP)).run sp)
      (simulateQ AuthL11.lImpl ((vRecv hkL gL P vpL c rec).run hL)) := by
  unfold vRecv; dsimp only; rw [hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L]
  by_cases hguard : (P.sendsIn c.1.1 || decide (e + 1 < c.1.1)) = true
  · simp only [hguard, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact AuthL11.LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb, rfl, hft, htab⟩))
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
    have hns : P.sendsIn c.1.1 = false := Bool.eq_false_iff.mpr hguard.1
    have htle : c.1.1 ≤ e + 1 := Nat.le_of_not_lt hguard.2
    by_cases hnew : c.1.1 = e + 1
    · simp only [hnew, ↓reduceIte]
      have hmax : max e (e + 1) = e + 1 := Nat.max_eq_right (Nat.le_succ e)
      cases hTn : c.1.2 with
      | none =>
        simp only [pure_bind, StateT.run_pure, simulateQ_pure]
        exact AuthL11.LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb, rfl, hft, htab⟩))
      | some Tn =>
        simp only [StateT.run_bind, simulateQ_bind]
        have hns_e1 : P.sendsIn (e + 1) = false := hnew ▸ hns
        refine (hstart Tn hnew hTn).bind ?_
        rintro ⟨⟨res_srP, hP1⟩, sp1⟩ ⟨res_srL, hL1⟩ hsr
        rcases hsr with hnone | ⟨hP_none, hL_none, rfl, rfl, rfl⟩ |
          ⟨γ', σP, σL, k, hP_some, hL_some, hσ_rel, hσ1, hb1, hcP1, hcr1, hlcP1, hcL1, hlcL1,
            hft1, htab1, hcache_hit⟩
        · dsimp only at hnone; subst hnone
          simp only [pure_bind, StateT.run_pure, simulateQ_pure]
          exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · dsimp only at hP_none hL_none; subst hP_none hL_none
          simp only [pure_bind, StateT.run_pure, simulateQ_pure]
          exact AuthL11.LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb, rfl, hft, htab⟩))
        · dsimp only at hP_some hL_some; subst hP_some hL_some
          simp only [pure_bind, Function.update_self]
          rw [← hnew, hfsRecvP, hfsRecvL, hnew]
          cases hfs : fs.receive (fs.initReceiver k) c.1 c.2 with
          | none =>
            simp only [pure_bind, StateT.run_pure, simulateQ_pure]
            exact AuthL11.LeComp.pure
              (Or.inr (Or.inl ⟨rfl, rfl, hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1, hft1, htab1⟩))
          | some out =>
            rcases out with ⟨rs', i', m'⟩
            simp only [pure_bind, StateT.run_pure, simulateQ_pure]; refine AuthL11.LeComp.pure ?_
            dsimp only [VRecvRelBucketGen]; rw [hnew, hmax]
            refine Or.inr (Or.inr ⟨_, _, i', m', rfl, rfl, le_rfl, hns_e1, ?_,
              hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1, hft1, htab1, fun hle_e => by omega, ?_⟩)
            · refine ⟨rfl, rfl, rfl, rfl, rfl, hvp.Tcur_eq, hvp.vS_eq, ?_, hσ_rel⟩
              intro t'; dsimp only; rw [Function.update_idem, Function.update_idem]
              by_cases ht' : t' = e + 1
              · subst ht'; simp only [Function.update_self]
              · simp only [Function.update_of_ne ht', hvp.vR_eq t']
            · intro _; refine ⟨⟨Tn, hTn⟩, fun tn0 σp σl kc htn0 hcP_eq hcL_eq => ?_⟩
              rw [hTn] at htn0; cases htn0; exact hcache_hit σp σl kc hcP_eq hcL_eq
    · simp only [hnew, ↓reduceIte, pure_bind]
      have htle_e : c.1.1 ≤ e := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
      have hmax : max e c.1.1 = e := Nat.max_eq_left htle_e
      rcases hvRL : vpL.vR c.1.1 with _ | rs
      · have hvRP : vpP.vR c.1.1 = none := (hvp.vR_eq c.1.1).trans hvRL
        simp only [hvRP, StateT.run_pure, simulateQ_pure]
        exact AuthL11.LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb, rfl, hft, htab⟩))
      · have hvRP : vpP.vR c.1.1 = some rs := (hvp.vR_eq c.1.1).trans hvRL
        simp only [hvRP]
        rw [hfsRecvP, hfsRecvL]
        cases hfs : fs.receive rs c.1 c.2 with
        | none =>
          simp only [pure_bind, StateT.run_pure, simulateQ_pure]
          exact AuthL11.LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb, rfl, hft, htab⟩))
        | some out =>
          rcases out with ⟨rs', i', m'⟩
          simp only [pure_bind, StateT.run_pure, simulateQ_pure]
          refine AuthL11.LeComp.pure (Or.inr (Or.inr ⟨_, _, i', m', rfl, rfl, htle, hns, ?_,
            rfl, rfl, rfl, rfl, rfl, hb, rfl, hft, htab,
            fun _ => ⟨rfl, rfl, rfl⟩, fun heq => False.elim (hnew heq)⟩))
          rw [hmax]
          refine ⟨hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L, hvp.γ_eq, hvp.Tcur_eq, hvp.vS_eq,
            ?_, hvp.root_eq⟩
          intro t'; dsimp only
          by_cases ht' : t' = c.1.1
          · subst ht'; simp only [Function.update_self]
          · simp only [Function.update_of_ne ht', hvp.vR_eq t']

theorem leComp_vRecvBucketForged
    [DecidableEq T] [DecidableEq I] [SampleableType KR] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    {e : ℕ} {P : Party}
    {gP : SM.GameState (VP Γ T (Option Sig) SS RS) M (Header T × E)}
    {gL : SM.GameState (VP Γ T Sig SS RS) M (Header T × E)}
    {vpP : VP Γ T (Option Sig) SS RS} {vpL : VP Γ T Sig SS RS}
    {c : Header T × E} {rec : Option (SM.Record M (Header T × E))}
    {hP : PRNGBucketState T Sig K I} {sp : PRFPRNG.GameState Sig I K}
    {hL : LocalBucketState T Sig K I}
    (hg_pl : postLeak tL gP = postLeak tL gL) (hvp : RelVPBucket e P vpP vpL)
    (hcache : ∀ t', RelCacheBucket (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' ≠ qep + 1 → hP.fTable t' = hL.fTable t')
    (htop : sp.table = hL.fTable (qep + 1)) (hb : sp.b = true) (he_le : e ≤ qep)
    (hpl_cr : hP.corrRoot.isSome = true → postLeak tL gL = true)
    (hcr_cache : ∀ eC σC, hP.corrRoot = some (eC, σC) →
      ∀ Tc σl k, hL.cache eC = some (Tc, σl, k) → σC = σl)
    (hσ_res : postLeak tL gL = true →
      ∀ s, resolveCorrRoot hP e vpP.root = some s → s = vpL.root)
    (hσ_qep : postLeak tL gL = false → e = qep → sp.σ = vpL.root) :
    AuthL11.LeComp (VRecvRelBucketGen (qep + 1) e P c vpP vpL hP sp hL)
      ((simulateQ (AuthL11.pImpl prng)
        ((vRecv (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par (qep + 1))
          gP P vpP c rec).run hP)).run sp)
      (simulateQ AuthL11.lImpl
        ((vRecv (hooksLocalBucket cka prng fs Δcka qep tL par)
          gL P vpL c rec).run hL)) :=
  leComp_vRecvBucketGen prng fs (qep + 1)
    (fun _ => rfl) (fun _ => rfl) hvp hft htop hb fun _ _ _ =>
      leComp_startRecvBucketForged cka prng fs Δcka qep tL par hg_pl hvp hcache hft htop
        hb he_le hpl_cr hcr_cache hσ_res hσ_qep

theorem leComp_vRecvBucketMain
    [DecidableEq T] [DecidableEq I] [SampleableType KR] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {e : ℕ} {P : Party}
    {gP : SM.GameState (VP Γ T (Option Sig) SS RS) M (Header T × E)}
    {gL : SM.GameState (VP Γ T Sig SS RS) M (Header T × E)}
    {vpP : VP Γ T (Option Sig) SS RS} {vpL : VP Γ T Sig SS RS}
    {c : Header T × E} {rec : Option (SM.Record M (Header T × E))}
    {hP : PRNGBucketState T Sig K I} {sp : PRFPRNG.GameState Sig I K}
    {hL : LocalBucketState T Sig K I}
    (hvp : RelVPBucket e P vpP vpL)
    (hcache : ∀ t', RelCacheBucket (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t')
    (htab : sp.table = hL.fTable t) (hb : sp.b = true)
    (hcr_cache : ∀ eC σC, hP.corrRoot = some (eC, σC) →
      ∀ Tc σl k, hL.cache eC = some (Tc, σl, k) → σC = σl) :
    AuthL11.LeComp (VRecvRelBucketGen t e P c vpP vpL hP sp hL)
      ((simulateQ (AuthL11.pImpl prng)
        ((vRecv (hooksPRNGBucketMain cka prng fs Δcka qep tL par t)
          gP P vpP c rec).run hP)).run sp)
      (simulateQ AuthL11.lImpl
        ((vRecv (hooksLocalBucketMain cka prng fs Δcka qep tL par)
          gL P vpL c rec).run hL)) :=
  leComp_vRecvBucketGen prng fs t
    (fun _ => rfl) (fun _ => rfl) hvp hft htab hb fun _ _ _ =>
      leComp_startRecvBucketMain cka prng fs Δcka qep tL par t hvp hcache hft htab hb hcr_cache

theorem sendsIn_succ_true_of_false (P : Party) (t : ℕ) (h : P.sendsIn t = false) :
    P.sendsIn (t + 1) = true := by
  cases P <;> simp [Party.sendsIn] at h ⊢ <;> omega

theorem epMgmt_le_qep {St Msg C : Type} {g s₁ : SM.GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hle : ∀ Q, g.epoch Q ≤ qep) (hep : g.epMgmt Δ qep P bad = some s₁) :
    (∀ Q, s₁.epoch Q ≤ qep) ∧ (P.sendsIn (g.epoch P + 1) = true → g.epoch P + 1 ≤ qep) := by
  unfold SM.GameState.epMgmt at hep
  by_cases hs : P.sendsIn (g.epoch P + 1) = true
  · simp only [hs, ↓reduceIte] at hep
    by_cases hq : qep < g.epoch P + 1
    · simp [hq] at hep
    · simp only [hq, ↓reduceIte, Option.some.injEq] at hep; subst hep
      have he1 : g.epoch P + 1 ≤ qep := by omega
      refine ⟨fun Q => ?_, fun _ => he1⟩
      by_cases hQ : Q = P
      · subst hQ; split <;> simp [SM.GameState.leak, he1]
      · split <;> simp [SM.GameState.leak, Function.update_of_ne hQ, hle Q]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hep
    by_cases hq : qep < g.epoch P
    · simp [hq] at hep
    · simp only [hq, ↓reduceIte, Option.some.injEq] at hep; subst hep
      exact ⟨hle, fun h => absurd h hs⟩

structure SyncTopRaw
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I))
    (sp : PRFPRNG.GameState Sig I K)
    (esL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)) : Prop where
  abortP : esP.abort = false
  abortL : esL.abort = false
  g_eq : AuthL11.eraseSt esP.g = AuthL11.eraseSt esL.g
  vp_rel : ∀ P, RelVPBucket (esL.g.epoch P) P (esP.g.st P) (esL.g.st P)
  cache_rel : ∀ t', RelCacheBucket (esP.h.cache t') (esL.h.cache t')
  fTable_ne : ∀ t0, t0 ≠ t → esP.h.fTable t0 = esL.h.fTable t0
  table_t : sp.table = esL.h.fTable t
  sp_b : sp.b = true
  epoch_le_qep : ∀ P, esL.g.epoch P ≤ qep
  comp_inv : ∀ pos ∈ esL.g.comp, SM.healedBy esL.g.tL (2 + Δcka) pos.epoch = false
  trans_epoch : ∀ r ∈ esL.g.trans,
    r.pos.epoch ≤ esL.g.epoch r.pos.sender ∧ r.ct.1.1 = r.pos.epoch
  vp_curCka : ∀ P, P.sendsIn (esL.g.epoch P + 1) = false → 0 < esL.g.epoch P →
    ∀ Tc, (esL.g.st P).curCkaMsg = some Tc →
      ∃ σc k, esL.h.cache (esL.g.epoch P) = some (Tc, σc, k)
  trans_cache : ∀ r ∈ esL.g.trans, 0 < r.pos.epoch →
    ∀ Tc, r.ct.1.2 = some Tc →
      ∃ σc k, esL.h.cache r.pos.epoch = some (Tc, σc, k)
  epoch_le : ∀ P, esL.g.epoch P ≤ esL.g.epoch P.other + 1
  epoch_sends : ∀ P, esL.g.epoch P.other < esL.g.epoch P → P.sendsIn (esL.g.epoch P) = true
  same_epoch_rootL : ∀ P Q, esL.g.epoch P = esL.g.epoch Q → (esL.g.st P).root = (esL.g.st Q).root
  cache_rootL : ∀ P Tc σc k, esL.h.cache (esL.g.epoch P) = some (Tc, σc, k) → σc = (esL.g.st P).root
  cache_rootP_none : esP.h.corrRoot = none →
    ∀ P Tc σp k, esP.h.cache (esL.g.epoch P) = some (Tc, σp, k) → (esP.g.st P).root = σp
  corrRoot_pl : esP.h.corrRoot.isSome = true → postLeak tL esL.g = true
  corrRoot_rel : ∀ eC σC, esP.h.corrRoot = some (eC, σC) →
    eC ≤ max (esL.g.epoch .A) (esL.g.epoch .B) ∧
    (∀ P, esL.g.epoch P = eC → σC = (esL.g.st P).root) ∧
    (∀ Tc σl k, esL.h.cache eC = some (Tc, σl, k) → σC = σl)
  root_ge_t : ∀ P, t ≤ esL.g.epoch P → (esP.g.st P).root = some (esL.g.st P).root
  cache_ge_t : ∀ e', t ≤ e' → ∀ Tc σc k, esL.h.cache e' = some (Tc, σc, k) →
    ∃ k', esP.h.cache e' = some (Tc, some σc, k')
  root_ge_tH_lt_t_pl : ∀ P, healEpoch tL ≤ esL.g.epoch P → esL.g.epoch P < t →
    ((esP.g.st P).root).isSome = true → postLeak tL esL.g = true
  some_mono_max : esP.h.corrRoot = none →
    ∀ P, healEpoch tL ≤ esL.g.epoch P → ((esP.g.st P).root).isSome = true →
      (∀ Q, esL.g.epoch Q = max (esL.g.epoch .A) (esL.g.epoch .B) →
        (esP.g.st Q).root = some (esL.g.st Q).root) ∧
      (∀ Tc σl k, esL.h.cache (max (esL.g.epoch .A) (esL.g.epoch .B)) = some (Tc, σl, k) →
        ∃ k', esP.h.cache (max (esL.g.epoch .A) (esL.g.epoch .B)) = some (Tc, some σl, k'))
  root_max : ∀ P, esL.g.epoch P = max (esL.g.epoch .A) (esL.g.epoch .B) →
    (esP.g.st P).root = some (esL.g.st P).root ∨
    esP.h.corrRoot = some (max (esL.g.epoch .A) (esL.g.epoch .B), (esL.g.st P).root) ∨
    ((esP.g.st P).root = none ∧ esP.h.corrRoot = none ∧ (esL.g.st P).root = sp.σ)
  cache_max : ∀ Tc σc k,
    esL.h.cache (max (esL.g.epoch .A) (esL.g.epoch .B)) = some (Tc, σc, k) →
    (∃ k', esP.h.cache (max (esL.g.epoch .A) (esL.g.epoch .B)) = some (Tc, some σc, k')) ∨
    esP.h.corrRoot = some (max (esL.g.epoch .A) (esL.g.epoch .B), σc) ∨
    (esP.h.corrRoot = none ∧ σc = sp.σ)
  pl_false_max_lt_t : max (esL.g.epoch .A) (esL.g.epoch .B) < t → postLeak tL esL.g = false →
    (∀ P, esL.g.epoch P = max (esL.g.epoch .A) (esL.g.epoch .B) → (esL.g.st P).root = sp.σ) ∧
    (∀ Tc σc k, esL.h.cache (max (esL.g.epoch .A) (esL.g.epoch .B)) = some (Tc, σc, k) → σc = sp.σ)
  lc_eq : esP.h.lc = esL.h.lc
  pl_false_lc_none : postLeak tL esL.g = false → esP.h.lc = none
  lc_le_qep : ∀ e, esL.h.lc = some e → e ≤ qep

@[expose] def StepRelTopRaw {α : Type}
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (rP : (α × EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)) ×
      PRFPRNG.GameState Sig I K)
    (rL : α × EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)) : Prop :=
  rP.1.2.abort = true ∨ (rP.1.1 = rL.1 ∧ SyncTopRaw prng Δcka qep tL t rP.1.2 rP.2 rL.2)

theorem resolveCorrRoot_eq_of_syncTopRaw
    {prng : PRFPRNG KR Sig I K} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
    {esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)}
    {sp : PRFPRNG.GameState Sig I K}
    {esL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL) (P : Party) (s : Sig)
    (hres : resolveCorrRoot esP.h (esL.g.epoch P) (esP.g.st P).root = some s) :
    s = (esL.g.st P).root := by
  cases hrP : (esP.g.st P).root with
  | some σ0 =>
    rw [hrP, resolveCorrRoot] at hres
    exact (hsync.vp_rel P).root_eq s (Option.some.inj hres ▸ hrP)
  | none =>
    rw [hrP, resolveCorrRoot] at hres
    cases hcr : esP.h.corrRoot with
    | none => simp [hcr] at hres
    | some p =>
      rcases p with ⟨eC, σC⟩; rw [hcr] at hres; dsimp only at hres
      split at hres
      · rename_i h_eq; rw [beq_iff_eq] at h_eq; injection hres with hs
        exact hs.symm.trans ((hsync.corrRoot_rel eC σC hcr).2.1 P h_eq)
      · cases hres

theorem syncTopRaw_h_step
    {prng : PRFPRNG KR Sig I K} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
    {esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)}
    {sp sp1 : PRFPRNG.GameState Sig I K}
    {esL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)}
    {hP1 : PRNGBucketState T Sig K I} {hL1 : LocalBucketState T Sig K I}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hcP1 : hP1.cache = esP.h.cache) (hcr1 : hP1.corrRoot = esP.h.corrRoot)
    (hlcP1 : hP1.lc = esP.h.lc) (hcL1 : hL1.cache = esL.h.cache) (hlcL1 : hL1.lc = esL.h.lc)
    (hb1 : sp1.b = true) (hσ1 : sp1.σ = sp.σ)
    (hft1 : ∀ t', t' ≠ t → hP1.fTable t' = hL1.fTable t')
    (htab1 : sp1.table = hL1.fTable t) :
    SyncTopRaw prng Δcka qep tL t { esP with h := hP1 } sp1 { esL with h := hL1 } :=
  ⟨hsync.abortP, hsync.abortL, hsync.g_eq, hsync.vp_rel,
    fun t' => by rw [hcP1, hcL1]; exact hsync.cache_rel t',
    hft1, htab1, hb1, hsync.epoch_le_qep, hsync.comp_inv, hsync.trans_epoch,
    fun P h1 h2 Tc h3 => by rw [hcL1]; exact hsync.vp_curCka P h1 h2 Tc h3,
    fun r hr h1 Tc h2 => by rw [hcL1]; exact hsync.trans_cache r hr h1 Tc h2,
    hsync.epoch_le, hsync.epoch_sends, hsync.same_epoch_rootL,
    fun P Tc σc k hc => hsync.cache_rootL P Tc σc k (hcL1 ▸ hc),
    fun hcr P Tc σp k hc => hsync.cache_rootP_none (hcr1 ▸ hcr) P Tc σp k (hcP1 ▸ hc),
    fun hcr => hsync.corrRoot_pl (hcr1 ▸ hcr),
    fun eC σC hcr => by
      obtain ⟨h1, h2, h3⟩ := hsync.corrRoot_rel eC σC (hcr1 ▸ hcr)
      exact ⟨h1, h2, fun Tc σl k hc => h3 Tc σl k (hcL1 ▸ hc)⟩,
    hsync.root_ge_t,
    fun e' he' Tc σc k hc => by
      obtain ⟨k', hk'⟩ := hsync.cache_ge_t e' he' Tc σc k (hcL1 ▸ hc)
      exact ⟨k', by rw [hcP1]; exact hk'⟩,
    hsync.root_ge_tH_lt_t_pl,
    fun hcr P hge his => by
      obtain ⟨h1, h2⟩ := hsync.some_mono_max (hcr1 ▸ hcr) P hge his
      exact ⟨h1, fun Tc σl k hc => by rw [hcP1]; exact h2 Tc σl k (hcL1 ▸ hc)⟩,
    fun P hmax => by
      rcases hsync.root_max P hmax with h1 | h2 | ⟨h3, h4, h5⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hcr1.trans h2))
      · exact Or.inr (Or.inr ⟨h3, hcr1.trans h4, h5.trans hσ1.symm⟩),
    fun Tc σc k hc => by
      rcases hsync.cache_max Tc σc k (hcL1 ▸ hc) with ⟨k', h1⟩ | h2 | ⟨h3, h4⟩
      · exact Or.inl ⟨k', by rw [hcP1]; exact h1⟩
      · exact Or.inr (Or.inl (hcr1.trans h2))
      · exact Or.inr (Or.inr ⟨hcr1.trans h3, h4.trans hσ1.symm⟩),
    fun hlt hpl => ⟨fun P hmax => ((hsync.pl_false_max_lt_t hlt hpl).1 P hmax).trans hσ1.symm,
      fun Tc σc k hc => ((hsync.pl_false_max_lt_t hlt hpl).2 Tc σc k (hcL1 ▸ hc)).trans hσ1.symm⟩,
    by rw [hlcP1, hlcL1]; exact hsync.lc_eq,
    fun hpl => hlcP1.trans (hsync.pl_false_lc_none hpl),
    fun e he => hsync.lc_le_qep e (hlcL1 ▸ he)⟩

theorem syncTopRaw_set_win [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {prng : PRFPRNG KR Sig I K} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
    {esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)}
    {sp : PRFPRNG.GameState Sig I K}
    {esL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL) :
    SyncTopRaw prng Δcka qep tL t
      { esP with g := { esP.g with win := true } } sp
      { esL with g := { esL.g with win := true } } := by
  have hg := hsync.g_eq
  refine ⟨hsync.abortP, hsync.abortL, ?_, hsync.vp_rel, hsync.cache_rel, hsync.fTable_ne,
    hsync.table_t, hsync.sp_b, hsync.epoch_le_qep, hsync.comp_inv, hsync.trans_epoch,
    hsync.vp_curCka, hsync.trans_cache, hsync.epoch_le, hsync.epoch_sends,
    hsync.same_epoch_rootL, hsync.cache_rootL, hsync.cache_rootP_none,
    hsync.corrRoot_pl, hsync.corrRoot_rel, hsync.root_ge_t, hsync.cache_ge_t,
    hsync.root_ge_tH_lt_t_pl, hsync.some_mono_max,
    hsync.root_max, hsync.cache_max, hsync.pl_false_max_lt_t, hsync.lc_eq,
    hsync.pl_false_lc_none, hsync.lc_le_qep⟩
  simp [AuthL11.eraseSt, AuthL11.eraseSt_epoch hg, AuthL11.eraseSt_idx hg,
    AuthL11.eraseSt_tL hg, AuthL11.eraseSt_trans hg, AuthL11.eraseSt_chall hg,
    AuthL11.eraseSt_comp hg, AuthL11.eraseSt_maxAcc hg, AuthL11.eraseSt_b hg,
    AuthL11.eraseSt_leaks hg, AuthL11.eraseSt_corrs hg]

@[simp]
theorem run_commitE_PRNGBucket
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (s : Ctx Γ T (Option Sig) SS RS M E) (P : Party)
    (old new : VP Γ T (Option Sig) SS RS) (pos : SM.Pos)
    (es : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)) :
    (commitE (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t) s P old new pos).run es =
      pure (some (s.accept P new pos), es) := by
  simp [commitE, hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen]

@[simp]
theorem run_commitE_LocalBucket
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (s : Ctx Γ T Sig SS RS M E) (P : Party)
    (old new : VP Γ T Sig SS RS) (pos : SM.Pos)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)) :
    (commitE (hooksLocalBucket cka prng fs Δcka qep tL par) s P old new pos).run es =
      pure (some (s.accept P new pos), es) := by
  simp [commitE, hooksLocalBucket]

@[simp]
theorem run_commitE_PRNGBucketMain
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (s : Ctx Γ T (Option Sig) SS RS M E) (P : Party)
    (old new : VP Γ T (Option Sig) SS RS) (pos : SM.Pos)
    (es : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)) :
    (commitE (hooksPRNGBucketMain cka prng fs Δcka qep tL par t) s P old new pos).run es =
      pure (some (s.accept P new pos), es) := by
  simp [commitE, hooksPRNGBucketMain, hooksPRNGBucketMainGen, hooksPRNGBucketHybridGen]

@[simp]
theorem run_commitE_LocalBucketMain
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (s : Ctx Γ T Sig SS RS M E) (P : Party)
    (old new : VP Γ T Sig SS RS) (pos : SM.Pos)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)) :
    (commitE (hooksLocalBucketMain cka prng fs Δcka qep tL par) s P old new pos).run es =
      pure (some (s.accept P new pos), es) := by
  simp [commitE, hooksLocalBucketMain, hooksLocalBucket]

theorem syncTopRaw_of_vRecv_accept
    [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {prng : PRFPRNG KR Sig I K} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
    {esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)}
    {sp sp1 : PRFPRNG.GameState Sig I K}
    {esL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)}
    {hP1 : PRNGBucketState T Sig K I} {hL1 : LocalBucketState T Sig K I}
    {P : Party} {c : Header T × E}
    {vpP' : VP Γ T (Option Sig) SS RS} {vpL' : VP Γ T Sig SS RS} {pos : SM.Pos}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hpos_ep : pos.epoch = c.1.1) (htle : c.1.1 ≤ esL.g.epoch P + 1) (hns : P.sendsIn c.1.1 = false)
    (hvp' : RelVPBucket (max (esL.g.epoch P) c.1.1) P vpP' vpL')
    (hcP1 : hP1.cache = esP.h.cache) (hcr1 : hP1.corrRoot = esP.h.corrRoot)
    (hlcP1 : hP1.lc = esP.h.lc) (hcL1 : hL1.cache = esL.h.cache) (hlcL1 : hL1.lc = esL.h.lc)
    (hb1 : sp1.b = true) (hσ1 : sp1.σ = sp.σ)
    (hft1 : ∀ t', t' ≠ t → hP1.fTable t' = hL1.fTable t')
    (htab1 : sp1.table = hL1.fTable t)
    (hroot_le : c.1.1 ≤ esL.g.epoch P →
      vpP'.root = (esP.g.st P).root ∧ vpL'.root = (esL.g.st P).root ∧
        vpL'.curCkaMsg = (esL.g.st P).curCkaMsg)
    (hnew_hit : c.1.1 = esL.g.epoch P + 1 →
      (∃ tn0, c.1.2 = some tn0) ∧
        ∀ tn0 σp σl kc, c.1.2 = some tn0 → esP.h.cache (esL.g.epoch P + 1) = some (tn0, σp, kc) →
          esL.h.cache (esL.g.epoch P + 1) = some (tn0, σl, kc) →
          vpP'.root = resolveCorrRoot esP.h (esL.g.epoch P + 1) σp ∧ vpL'.root = σl)
    (hnew_other : c.1.1 = esL.g.epoch P + 1 →
      c.1.1 ≤ esL.g.epoch P.other ∧
        ∀ tn0, c.1.2 = some tn0 → ∃ σc kc, esL.h.cache (esL.g.epoch P + 1) = some (tn0, σc, kc)) :
    SyncTopRaw prng Δcka qep tL t
      { esP with g := esP.g.accept P vpP' pos, h := hP1 } sp1
      { esL with g := esL.g.accept P vpL' pos, h := hL1 } := by
  have hacc_ep : (esL.g.accept P vpL' pos).epoch =
      Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) := by
    dsimp only [SM.GameState.accept, SM.GameState.delete]
    rw [hpos_ep]
  by_cases hnew : c.1.1 = esL.g.epoch P + 1
  · have hc_le := (hnew_other hnew).1
    have heq_other : esL.g.epoch P.other = esL.g.epoch P + 1 := by
      have := hsync.epoch_le P.other; rw [Party.other_other] at this; omega
    have hmax_old : max (esL.g.epoch .A) (esL.g.epoch .B) = esL.g.epoch P + 1 := by
      cases P <;> simp [Party.other] at heq_other ⊢ <;> omega
    obtain ⟨⟨tn0, htn0⟩, hhit⟩ := hnew_hit hnew
    obtain ⟨σl, kc, hcL_e1⟩ := (hnew_other hnew).2 tn0 htn0
    obtain ⟨σp0, hcP_e1, hσ_rel0⟩ : ∃ σp0,
        esP.h.cache (esL.g.epoch P + 1) = some (tn0, σp0, kc) ∧ (∀ s, σp0 = some s → s = σl) := by
      rcases hsync.cache_rel (esL.g.epoch P + 1) with ⟨_, hcL_none⟩ | ⟨Tc', σp, σl', k', hcP_eq, hcL_eq', hσ_rel⟩
      · rw [hcL_e1] at hcL_none; cases hcL_none
      · rw [hcL_e1] at hcL_eq'; injection hcL_eq' with hcL_eq'
        rcases Prod.mk.inj hcL_eq' with ⟨hTc', hrest⟩
        rcases Prod.mk.inj hrest with ⟨hσl', hk'⟩; subst Tc' σl' k'
        exact ⟨σp, hcP_eq, hσ_rel⟩
    obtain ⟨hvpP_r, hvpL_r⟩ := hhit tn0 σp0 σl kc htn0 hcP_e1 hcL_e1
    have hσl_other : σl = (esL.g.st P.other).root :=
      hsync.cache_rootL P.other tn0 σl kc (heq_other.symm ▸ hcL_e1)
    have hmax_e1 : max (esL.g.epoch P) c.1.1 = esL.g.epoch P + 1 := by omega
    have hvpL_other : vpL'.root = (esL.g.st P.other).root := hvpL_r.trans hσl_other
    have hep_new : ∀ Q, (esL.g.accept P vpL' pos).epoch Q = esL.g.epoch P + 1 := by
      intro Q; rw [hacc_ep, hmax_e1]
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self]
      · simp only [Function.update_of_ne hQ]
        have hQo : Q = P.other := by cases Q <;> cases P <;> first | rfl | contradiction
        rw [hQo, heq_other]
    have hrL_new : ∀ Q, ((esL.g.accept P vpL' pos).st Q).root = (esL.g.st P.other).root := by
      intro Q; dsimp only [SM.GameState.accept, SM.GameState.delete]
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, hvpL_other]
      · simp only [Function.update_of_ne hQ]
        have hQo : Q = P.other := by cases Q <;> cases P <;> first | rfl | contradiction
        rw [hQo]
    have hrP_new_none : esP.h.corrRoot = none →
        ∀ Q, ((esP.g.accept P vpP' pos).st Q).root = (esP.g.st P.other).root := by
      intro hcr Q; dsimp only [SM.GameState.accept, SM.GameState.delete]
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self]
        have hres_eq : resolveCorrRoot esP.h (esL.g.epoch P + 1) σp0 = σp0 := by cases σp0 <;> simp [resolveCorrRoot, hcr]
        rw [hvpP_r, hres_eq, hsync.cache_rootP_none hcr P.other tn0 σp0 kc (heq_other.symm ▸ hcP_e1)]
      · simp only [Function.update_of_ne hQ]
        have hQo : Q = P.other := by cases Q <;> cases P <;> first | rfl | contradiction
        rw [hQo]
    have hmax_new : max ((esL.g.accept P vpL' pos).epoch .A) ((esL.g.accept P vpL' pos).epoch .B) =
        max (esL.g.epoch .A) (esL.g.epoch .B) := by rw [hep_new .A, hep_new .B, Nat.max_self, hmax_old]
    refine ⟨hsync.abortP, hsync.abortL, AuthL11.eraseSt_accept hsync.g_eq P vpP' vpL' pos,
      ?_, fun t' => by rw [hcP1, hcL1]; exact hsync.cache_rel t', hft1, htab1, hb1,
      fun Q => by dsimp only; rw [hep_new Q, ← heq_other]; exact hsync.epoch_le_qep P.other,
      AuthL11.comp_inv_accept esL.g (2 + Δcka) P vpL' pos hsync.comp_inv, ?_, ?_, ?_,
      fun Q => by dsimp only; rw [hep_new Q, hep_new Q.other]; omega,
      fun Q hlt => by dsimp only at hlt ⊢; rw [hep_new Q, hep_new Q.other] at hlt; omega,
      fun Q1 Q2 _ => by dsimp only; rw [hrL_new Q1, hrL_new Q2], ?_, ?_,
      fun hcr => by dsimp only [SM.GameState.accept, postLeak] at hcr ⊢; rw [hcr1] at hcr; exact hsync.corrRoot_pl hcr,
      ?_, ?_,
      fun e' he' Tc σc k hc => by
        dsimp only at hc ⊢; rw [hcP1]
        exact hsync.cache_ge_t e' he' Tc σc k (hcL1 ▸ hc),
      ?_, ?_, ?_, ?_, ?_,
      by rw [hlcP1, hlcL1]; exact hsync.lc_eq,
      fun hpl => by dsimp only [SM.GameState.accept, postLeak] at hpl ⊢; exact hlcP1.trans (hsync.pl_false_lc_none hpl),
      fun e he => hsync.lc_le_qep e (hlcL1 ▸ he)⟩
    · intro Q; dsimp only; rw [hacc_ep]; dsimp only [SM.GameState.accept]
      by_cases hQ : Q = P <;> [subst Q; skip]
      · simp only [Function.update_self]; exact hvp'
      · simp only [Function.update_of_ne hQ]; exact hsync.vp_rel Q
    · intro r' hr'; dsimp only at hr' ⊢; rw [hacc_ep]
      simp only [SM.GameState.accept, SM.GameState.delete, List.mem_filter] at hr'
      obtain ⟨h1, h2⟩ := hsync.trans_epoch r' hr'.1; refine ⟨?_, h2⟩
      by_cases hQ : r'.pos.sender = P
      · rw [hQ, Function.update_self]; rw [hQ] at h1; omega
      · rw [Function.update_of_ne hQ]; exact h1
    · intro Q hns_Q hpos_Q Tc hTc; dsimp only at hns_Q hpos_Q hTc ⊢; rw [hcL1]; dsimp only [SM.GameState.accept] at hTc
      by_cases hQ : Q = P
      · subst Q; rw [hep_new P, sendsIn_succ_true_of_false P (esL.g.epoch P + 1) (hnew ▸ hns)] at hns_Q; cases hns_Q
      · rw [hacc_ep] at hns_Q hpos_Q ⊢; simp only [Function.update_of_ne hQ] at hns_Q hpos_Q hTc ⊢
        exact hsync.vp_curCka Q hns_Q hpos_Q Tc hTc
    · intro r' hr' hpos_r Tc hTc; dsimp only at hr' ⊢; rw [hcL1]
      simp only [SM.GameState.accept, SM.GameState.delete, List.mem_filter] at hr'
      exact hsync.trans_cache r' hr'.1 hpos_r Tc hTc
    · intro Q Tc σc k hc_eq; dsimp only at hc_eq ⊢; rw [hep_new Q, hcL1] at hc_eq; rw [hrL_new Q]
      exact hsync.cache_rootL P.other Tc σc k (heq_other.symm ▸ hc_eq)
    · intro hcr_none Q Tc σp k hc_eq; dsimp only at hcr_none hc_eq ⊢
      rw [hcr1] at hcr_none; rw [hep_new Q, hcP1] at hc_eq; rw [hrP_new_none hcr_none Q]
      exact hsync.cache_rootP_none hcr_none P.other Tc σp k (heq_other.symm ▸ hc_eq)
    · intro eC σC hcr_eq; dsimp only at hcr_eq ⊢; rw [hcr1] at hcr_eq; rw [hmax_new, hcL1]
      obtain ⟨heC_le, heC_root, heC_cache⟩ := hsync.corrRoot_rel eC σC hcr_eq
      exact ⟨heC_le, fun Q hQ_ep => by rw [hep_new Q] at hQ_ep; rw [hrL_new Q]; exact heC_root P.other (heq_other.trans hQ_ep), heC_cache⟩
    · intro Q hge_t; dsimp only at hge_t ⊢; rw [hep_new Q] at hge_t; rw [hrL_new Q]
      by_cases hQ : Q = P
      · subst Q; dsimp only [SM.GameState.accept]; simp only [Function.update_self]
        obtain ⟨k', hcP_some⟩ := hsync.cache_ge_t (esL.g.epoch P + 1) hge_t tn0 σl kc hcL_e1
        rw [hcP_e1] at hcP_some; injection hcP_some with hcP_some
        rcases Prod.mk.inj hcP_some with ⟨_, hrest⟩; rcases Prod.mk.inj hrest with ⟨hσp0, _⟩; subst σp0
        simp [resolveCorrRoot, hvpP_r, hσl_other]
      · dsimp only [SM.GameState.accept, SM.GameState.delete]; simp only [Function.update_of_ne hQ]
        have hQo : Q = P.other := by cases Q <;> cases P <;> first | rfl | contradiction
        rw [hQo]; exact hsync.root_ge_t P.other (heq_other.symm ▸ hge_t)
    · intro Q hge his_lt his; dsimp only at hge his_lt his ⊢; dsimp only [SM.GameState.accept, postLeak]
      by_cases hcr_some : esP.h.corrRoot.isSome = true
      · exact hsync.corrRoot_pl hcr_some
      · have hcr_none := Option.not_isSome_iff_eq_none.mp hcr_some
        rw [hep_new Q] at hge his_lt; rw [hrP_new_none hcr_none Q] at his
        exact hsync.root_ge_tH_lt_t_pl P.other (heq_other.symm ▸ hge) (heq_other.symm ▸ his_lt) his
    · intro hcr_none Q0 hge his; dsimp only at hcr_none hge his ⊢
      rw [hcr1] at hcr_none; rw [hep_new Q0] at hge; rw [hrP_new_none hcr_none Q0] at his; rw [hmax_new, hcP1, hcL1]
      obtain ⟨hm1, hm2⟩ := hsync.some_mono_max hcr_none P.other (heq_other.symm ▸ hge) his
      exact ⟨fun Q _ => by rw [hrP_new_none hcr_none Q, hrL_new Q]; exact hm1 P.other (heq_other.trans hmax_old.symm), hm2⟩
    · intro Q hQ_max; dsimp only at hQ_max ⊢; rw [hmax_new] at hQ_max ⊢
      by_cases hQ : Q = P
      · subst Q; dsimp only [SM.GameState.accept]; simp only [Function.update_self]
        rcases hsync.cache_max tn0 σl kc (hmax_old.symm ▸ hcL_e1) with ⟨k', hcP_some⟩ | hcr_max | ⟨hcr_none, hσl_sp⟩
        · rw [hmax_old, hcP_e1] at hcP_some; injection hcP_some with hcP_some
          rcases Prod.mk.inj hcP_some with ⟨_, hrest⟩; rcases Prod.mk.inj hrest with ⟨hσp0, _⟩; subst σp0
          exact Or.inl (by simp [resolveCorrRoot, hvpP_r, hvpL_r])
        · exact Or.inr (Or.inl (by rw [hcr1, hvpL_r]; exact hcr_max))
        · cases σp0 with
          | some s0 => exact Or.inl (by simp [resolveCorrRoot, hvpP_r, hvpL_r, hσ_rel0 s0 rfl])
          | none => exact Or.inr (Or.inr ⟨by simp [resolveCorrRoot, hvpP_r, hcr_none], hcr1.trans hcr_none, hvpL_r.trans (hσl_sp.trans hσ1.symm)⟩)
      · dsimp only [SM.GameState.accept, SM.GameState.delete]; simp only [Function.update_of_ne hQ]
        have hQo : Q = P.other := by cases Q <;> cases P <;> first | rfl | contradiction
        rw [hQo]; rcases hsync.root_max P.other (heq_other.trans hmax_old.symm) with h1 | h2 | ⟨h3, h4, h5⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl (hcr1.trans h2))
        · exact Or.inr (Or.inr ⟨h3, hcr1.trans h4, h5.trans hσ1.symm⟩)
    · intro Tc σc k hc_max; dsimp only at hc_max ⊢; rw [hmax_new, hcL1] at hc_max; rw [hmax_new]
      rcases hsync.cache_max Tc σc k hc_max with ⟨k', h1⟩ | h2 | ⟨h3, h4⟩
      · exact Or.inl ⟨k', by rw [hcP1]; exact h1⟩
      · exact Or.inr (Or.inl (hcr1.trans h2))
      · exact Or.inr (Or.inr ⟨hcr1.trans h3, h4.trans hσ1.symm⟩)
    · intro hlt_max hpl; dsimp only at hlt_max; dsimp only [SM.GameState.accept, postLeak] at hpl
      rw [hmax_new] at hlt_max
      obtain ⟨hp1, hp2⟩ := hsync.pl_false_max_lt_t hlt_max hpl
      exact ⟨fun Q _ => by rw [hrL_new Q]; exact (hp1 P.other (heq_other.trans hmax_old.symm)).trans hσ1.symm,
        fun Tc σc k hc => by dsimp only at hc; rw [hmax_new, hcL1] at hc; exact (hp2 Tc σc k hc).trans hσ1.symm⟩
  · have htle_e : c.1.1 ≤ esL.g.epoch P := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
    have hmax_e : max (esL.g.epoch P) c.1.1 = esL.g.epoch P := Nat.max_eq_left htle_e
    have hep_old : (esL.g.accept P vpL' pos).epoch = esL.g.epoch := by rw [hacc_ep, hmax_e, Function.update_eq_self]
    have hrP_old : ∀ Q, ((esP.g.accept P vpP' pos).st Q).root = (esP.g.st Q).root := by
      intro Q; dsimp only [SM.GameState.accept, SM.GameState.delete]
      by_cases hQ : Q = P <;> [subst Q; skip] <;> simp [Function.update_self, Function.update_of_ne, (hroot_le htle_e).1, *]
    have hrL_old : ∀ Q, ((esL.g.accept P vpL' pos).st Q).root = (esL.g.st Q).root := by
      intro Q; dsimp only [SM.GameState.accept, SM.GameState.delete]
      by_cases hQ : Q = P <;> [subst Q; skip] <;> simp [Function.update_self, Function.update_of_ne, (hroot_le htle_e).2.1, *]
    have hcurL_old : ∀ Q, ((esL.g.accept P vpL' pos).st Q).curCkaMsg = (esL.g.st Q).curCkaMsg := by
      intro Q; dsimp only [SM.GameState.accept, SM.GameState.delete]
      by_cases hQ : Q = P <;> [subst Q; skip] <;> simp [Function.update_self, Function.update_of_ne, (hroot_le htle_e).2.2, *]
    refine ⟨hsync.abortP, hsync.abortL, AuthL11.eraseSt_accept hsync.g_eq P vpP' vpL' pos,
      ?_, fun t' => by rw [hcP1, hcL1]; exact hsync.cache_rel t', hft1, htab1, hb1,
      fun Q => by dsimp only; rw [hep_old]; exact hsync.epoch_le_qep Q,
      AuthL11.comp_inv_accept esL.g (2 + Δcka) P vpL' pos hsync.comp_inv,
      fun r' hr' => by dsimp only at hr' ⊢; rw [hep_old]; simp only [SM.GameState.accept, SM.GameState.delete, List.mem_filter] at hr'; exact hsync.trans_epoch r' hr'.1,
      fun Q h1 h2 Tc h3 => by dsimp only at h1 h2 h3 ⊢; rw [hep_old] at h1 h2 ⊢; rw [hcurL_old Q] at h3; rw [hcL1]; exact hsync.vp_curCka Q h1 h2 Tc h3,
      fun r' hr' h1 Tc h2 => by dsimp only at hr' ⊢; rw [hcL1]; simp only [SM.GameState.accept, SM.GameState.delete, List.mem_filter] at hr'; exact hsync.trans_cache r' hr'.1 h1 Tc h2,
      fun Q => by dsimp only; rw [hep_old]; exact hsync.epoch_le Q,
      fun Q hlt => by dsimp only at hlt ⊢; rw [hep_old] at hlt ⊢; exact hsync.epoch_sends Q hlt,
      fun Q1 Q2 heq => by dsimp only at heq ⊢; rw [hep_old] at heq; rw [hrL_old Q1, hrL_old Q2]; exact hsync.same_epoch_rootL Q1 Q2 heq,
      fun Q Tc σc k hc => by dsimp only at hc ⊢; rw [hep_old, hcL1] at hc; rw [hrL_old Q]; exact hsync.cache_rootL Q Tc σc k hc,
      fun hcr Q Tc σp k hc => by dsimp only at hcr hc ⊢; rw [hcr1] at hcr; rw [hep_old, hcP1] at hc; rw [hrP_old Q]; exact hsync.cache_rootP_none hcr Q Tc σp k hc,
      fun hcr => by dsimp only [SM.GameState.accept, postLeak] at hcr ⊢; rw [hcr1] at hcr; exact hsync.corrRoot_pl hcr,
      ?_,
      fun Q hge_t => by dsimp only at hge_t ⊢; rw [hep_old] at hge_t; rw [hrP_old Q, hrL_old Q]; exact hsync.root_ge_t Q hge_t,
      fun e' he' Tc σc k hc => by
        dsimp only at hc ⊢; rw [hcP1]
        exact hsync.cache_ge_t e' he' Tc σc k (hcL1 ▸ hc),
      fun Q hge hlt his => by dsimp only at hge hlt his ⊢; rw [hep_old] at hge hlt; rw [hrP_old Q] at his; exact hsync.root_ge_tH_lt_t_pl Q hge hlt his,
      ?_, ?_, ?_, ?_,
      by rw [hlcP1, hlcL1]; exact hsync.lc_eq,
      fun hpl => by dsimp only [SM.GameState.accept, postLeak] at hpl ⊢; exact hlcP1.trans (hsync.pl_false_lc_none hpl),
      fun e he => hsync.lc_le_qep e (hlcL1 ▸ he)⟩
    · intro Q; dsimp only; rw [hep_old]; dsimp only [SM.GameState.accept]
      by_cases hQ : Q = P <;> [subst Q; skip]
      · simp only [Function.update_self]; exact hmax_e ▸ hvp'
      · simp only [Function.update_of_ne hQ]; exact hsync.vp_rel Q
    · intro eC σC hcr; dsimp only at hcr ⊢; rw [hcr1] at hcr; rw [hep_old, hcL1]
      obtain ⟨h1, h2, h3⟩ := hsync.corrRoot_rel eC σC hcr
      exact ⟨h1, fun Q hQ => by rw [hrL_old Q]; exact h2 Q hQ, h3⟩
    · intro hcr Q0 hge his; dsimp only at hcr hge his ⊢
      rw [hcr1] at hcr; rw [hep_old] at hge ⊢; rw [hrP_old Q0] at his; rw [hcP1, hcL1]
      obtain ⟨hm1, hm2⟩ := hsync.some_mono_max hcr Q0 hge his
      exact ⟨fun Q hQ => by rw [hrP_old Q, hrL_old Q]; exact hm1 Q hQ, hm2⟩
    · intro Q hQ; dsimp only at hQ ⊢; rw [hep_old] at hQ ⊢; rw [hrP_old Q, hrL_old Q]
      rcases hsync.root_max Q hQ with h1 | h2 | ⟨h3, h4, h5⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hcr1.trans h2))
      · exact Or.inr (Or.inr ⟨h3, hcr1.trans h4, h5.trans hσ1.symm⟩)
    · intro Tc σc k hc; dsimp only at hc ⊢; rw [hep_old, hcL1] at hc; rw [hep_old]
      rcases hsync.cache_max Tc σc k hc with ⟨k', h1⟩ | h2 | ⟨h3, h4⟩
      · exact Or.inl ⟨k', by rw [hcP1]; exact h1⟩
      · exact Or.inr (Or.inl (hcr1.trans h2))
      · exact Or.inr (Or.inr ⟨hcr1.trans h3, h4.trans hσ1.symm⟩)
    · intro hlt_max hpl; dsimp only at hlt_max; dsimp only [SM.GameState.accept, postLeak] at hpl
      rw [hep_old] at hlt_max
      obtain ⟨hp1, hp2⟩ := hsync.pl_false_max_lt_t hlt_max hpl
      exact ⟨fun Q hQ => by dsimp only at hQ ⊢; rw [hep_old] at hQ; rw [hrL_old Q]; exact (hp1 Q hQ).trans hσ1.symm,
        fun Tc σc k hc => by dsimp only at hc; rw [hep_old, hcL1] at hc; exact (hp2 Tc σc k hc).trans hσ1.symm⟩

theorem syncTopRaw_init
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (γA γB : Γ) (ss : SS) (rs : RS) (σP : Option Sig) (σL : Sig)
    (hP0 : PRNGBucketState T Sig K I) (sp0 : PRFPRNG.GameState Sig I K)
    (hL0 : LocalBucketState T Sig K I) (hσ_rel : ∀ s, σP = some s → s = σL)
    (hge_some : t ≤ 0 → σP = some σL)
    (hlt_props : 0 < t → σP = (if 0 < healEpoch tL then some σL else none) ∧ sp0.σ = σL)
    (hcr0 : hP0.corrRoot = none) (hb0 : sp0.b = true)
    (hcP0 : hP0.cache = fun _ => none) (hlcP0 : hP0.lc = none)
    (hcL0 : hL0.cache = fun _ => none) (hlcL0 : hL0.lc = none)
    (hft0 : ∀ t', t' ≠ t → hP0.fTable t' = hL0.fTable t')
    (htab0 : sp0.table = hL0.fTable t) :
    SyncTopRaw (M := M) (E := E) prng Δcka qep tL t
      { g := { st := fun P => match P with | .A => (mkParties γA γB σP ss rs).1 | .B => (mkParties γA γB σP ss rs).2, b := false }, h := hP0 } sp0
      { g := { st := fun P => match P with | .A => (mkParties γA γB σL ss rs).1 | .B => (mkParties γA γB σL ss rs).2, b := false }, h := hL0 } := by
  refine ⟨rfl, rfl, rfl,
    fun P => (by cases P <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, hσ_rel⟩),
    fun t' => (by rw [hcP0, hcL0]; exact Or.inl ⟨rfl, rfl⟩),
    hft0, htab0, hb0, fun _ => (by simp),
    fun _ hpos => (by cases hpos), fun _ hr => (by cases hr),
    fun _ _ hpos => (by simp at hpos), fun _ hr => (by cases hr),
    fun _ => (by simp), fun _ hlt => (by simp at hlt),
    fun P Q _ => (by cases P <;> cases Q <;> rfl),
    fun _ _ _ _ hc => (by dsimp only at hc; rw [hcL0] at hc; cases hc),
    fun _ _ _ _ _ hc => (by dsimp only at hc; rw [hcP0] at hc; cases hc),
    fun hcr => (by dsimp only at hcr; rw [hcr0] at hcr; cases hcr),
    fun _ _ hcr => (by dsimp only at hcr; rw [hcr0] at hcr; cases hcr),
    fun P hge => (by dsimp only at hge; cases P <;> exact hge_some hge),
    fun _ _ _ _ _ hc => (by dsimp only at hc; rw [hcL0] at hc; cases hc),
    fun P hge hlt his => ?_, fun _ P hge his => ?_, fun P _ => ?_,
    fun _ _ _ hc => (by dsimp only at hc; rw [hcL0] at hc; cases hc),
    fun hlt_max _ => ?_,
    by dsimp only; rw [hlcP0, hlcL0],
    fun _ => hlcP0,
    fun _ he => by dsimp only at he; rw [hlcL0] at he; cases he⟩
  · dsimp only at hge hlt; have hnlt : ¬ (0 < healEpoch tL) := by omega
    cases P <;> simp [mkParties, (hlt_props hlt).1, hnlt] at his
  · dsimp only at hge
    by_cases ht0 : t ≤ 0
    · exact ⟨fun Q _ => (by cases Q <;> exact hge_some ht0),
        fun _ _ _ hc => (by dsimp only at hc; rw [hcL0] at hc; cases hc)⟩
    · have hlt : 0 < t := by omega
      have hnlt : ¬ (0 < healEpoch tL) := by omega
      cases P <;> simp [mkParties, (hlt_props hlt).1, hnlt] at his
  · by_cases ht0 : t ≤ 0
    · exact Or.inl (by cases P <;> exact hge_some ht0)
    · have hlt : 0 < t := by omega
      obtain ⟨hσP_eq, hsp_σ⟩ := hlt_props hlt
      by_cases hltH : 0 < healEpoch tL
      · exact Or.inl (by cases P <;> simp [mkParties, hσP_eq, hltH])
      · exact Or.inr (Or.inr ⟨by cases P <;> simp [mkParties, hσP_eq, hltH],
          hcr0, by cases P <;> exact hsp_σ.symm⟩)
  · dsimp only at hlt_max
    have hlt : 0 < t := by simpa using hlt_max
    have hsp_σ := (hlt_props hlt).2
    exact ⟨fun P _ => (by cases P <;> exact hsp_σ.symm),
      fun _ _ _ hc => (by dsimp only at hc; rw [hcL0] at hc; cases hc)⟩

theorem leComp_transmitEBucket_topGen
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (htH : healEpoch tL ≤ t)
    (P : Party) (m : M) (r_coins : Option CCoins)
    {esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)}
    {sp : PRFPRNG.GameState Sig I K}
    {esL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hsync_mode : P.sendsIn (esL.g.epoch P + 1) = true → t ≤ esL.g.epoch P →
      ∀ s₁L, esL.g.epMgmt (2 + Δcka) qep P r_coins.isSome = some s₁L →
        postLeak tL s₁L = true ∨
          (esL.g.epoch P = t ∧ (partyPar (Party.senderOf (t + 1)) == par) = false)) :
    AuthL11.LeComp (StepRelTopRaw prng Δcka qep tL t)
      ((simulateQ (AuthL11.pImpl prng)
        ((transmitEBucket (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t)
          (2 + Δcka) qep (P, m, r_coins)).run esP)).run sp)
      (simulateQ AuthL11.lImpl
        ((transmitEBucket (hooksLocalBucket cka prng fs Δcka qep tL par)
          (2 + Δcka) qep (P, m, r_coins)).run esL)) := by
  unfold transmitEBucket
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [hsync.abortP, hsync.abortL, AuthL11.eraseSt_win hsync.g_eq]
  by_cases habw : (false || esL.g.win) = true
  · simp only [habw, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    rcases AuthL11.epMgmt_sync hsync.g_eq (2 + Δcka) qep P r_coins.isSome with ⟨h1, h2⟩ |
      ⟨s₁P, s₁L, h1, h2, hs₁_er, hs₁P_st, hs₁L_st, hs₁_trans, hs₁_ep_fn, hs₁_comp_imp⟩
    · simp only [h1, h2, StateT.run_pure, simulateQ_pure]
      exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    · obtain ⟨hs₁_qep, he1_qep⟩ := epMgmt_le_qep hsync.epoch_le_qep h2
      simp only [h1, h2, hs₁P_st, hs₁L_st, StateT.run_bind, AuthL11.run_liftH, simulateQ_bind,
        bind_assoc]
      have hheq : P.sendsIn (esL.g.epoch P + 1) = true →
          esL.g.epoch P = esL.g.epoch P.other :=
        AuthL11.epoch_eq_other_of_sendsIn_succ hsync.epoch_le hsync.epoch_sends
      have he_lt : P.sendsIn (esL.g.epoch P + 1) = true → esL.g.epoch P + 1 < qep + 1 := by
        intro hsends; have := he1_qep hsends; omega
      have hpl_cr : P.sendsIn (esL.g.epoch P + 1) = true →
          esP.h.corrRoot.isSome = true → postLeak tL s₁L = true :=
        fun _ hcr => postLeak_epMgmt (hsync.corrRoot_pl hcr) h2
      have hσ_res : P.sendsIn (esL.g.epoch P + 1) = true →
          ∀ s, resolveCorrRoot esP.h (esL.g.epoch P) (esP.g.st P).root = some s →
            s = (esL.g.st P).root :=
        fun _ s hres => resolveCorrRoot_eq_of_syncTopRaw hsync P s hres
      have hge_t_some : P.sendsIn (esL.g.epoch P + 1) = true →
          t < esL.g.epoch P + 1 → (esP.g.st P).root = some (esL.g.st P).root :=
        fun _ hlt_t => hsync.root_ge_t P (by omega)
      have hgt_t_mode : P.sendsIn (esL.g.epoch P + 1) = true →
          t < esL.g.epoch P + 1 →
          postLeak tL s₁L = true ∨
            (esL.g.epoch P + 1 = t + 1 ∧ (partyPar (Party.senderOf (t + 1)) == par) = false) := by
        intro hsends hlt_t
        rcases hsync_mode hsends (by omega) s₁L h2 with hpl | ⟨he_eq, hpar_f⟩
        · exact Or.inl hpl
        · exact Or.inr ⟨by omega, hpar_f⟩
      have hσ_sp : P.sendsIn (esL.g.epoch P + 1) = true → esL.g.epoch P + 1 ≤ t →
          (postLeak tL s₁L = false ∨ resolveCorrRoot esP.h (esL.g.epoch P) (esP.g.st P).root = none) →
          esP.h.corrRoot = none ∧ sp.σ = (esL.g.st P).root := by
        intro hsends he1_le_t hdisj
        have hmax : esL.g.epoch P = max (esL.g.epoch .A) (esL.g.epoch .B) :=
          (AuthL11.max_epoch_eq_of_eq (hheq hsends)).symm
        have hlt_max : max (esL.g.epoch .A) (esL.g.epoch .B) < t := by omega
        rcases hdisj with hpl_s1 | hres_none
        · have hpl0 : postLeak tL esL.g = false := Bool.eq_false_iff.mpr fun ht => by
            rw [postLeak_epMgmt ht h2] at hpl_s1; cases hpl_s1
          have hcr0 : esP.h.corrRoot = none := Option.not_isSome_iff_eq_none.mp fun hcr => by
            rw [hsync.corrRoot_pl hcr] at hpl0; cases hpl0
          exact ⟨hcr0, ((hsync.pl_false_max_lt_t hlt_max hpl0).1 P hmax).symm⟩
        · rcases hsync.root_max P hmax with hrP_some | hcr_max | ⟨_, hcr0, hroot_sp⟩
          · rw [hrP_some, resolveCorrRoot] at hres_none; cases hres_none
          · cases hrP : (esP.g.st P).root with
            | some _ => rw [hrP, resolveCorrRoot] at hres_none; cases hres_none
            | none => simp [hrP, resolveCorrRoot, hcr_max, ← hmax] at hres_none
          · exact ⟨hcr0, hroot_sp.symm⟩
      refine (leComp_vSendBucketGen cka prng fs Δcka qep tL par t htH (eraseSt_postLeak hs₁_er)
        (hsync.vp_rel P) hsync.cache_rel hsync.fTable_ne hsync.table_t hsync.sp_b
        he_lt hpl_cr hσ_res hge_t_some hgt_t_mode hσ_sp).bind ?_
      rintro ⟨⟨res_vsP, hP1⟩, sp1⟩ ⟨res_vsL, hL1⟩ hvs
      rcases hvs with hnone | ⟨vpP', vpL', c, hP_eq, hL_eq, hc_hdr, hvp', hc_rel, hb1,
        hft1, htab1, hsends_props, hns_props⟩
      · dsimp only at hnone; subst hnone
        simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure,
          simulateQ_pure]
        exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      · dsimp only at hP_eq hL_eq; subst hP_eq hL_eq
        simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
        refine AuthL11.LeComp.pure ?_
        have hrec_eq : (⟨⟨P, s₁P.epoch P, s₁P.idx P + 1⟩, m, c⟩ : Record M (Header T × E)) =
            ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩ := by
          rw [AuthL11.eraseSt_epoch hs₁_er, AuthL11.eraseSt_idx hs₁_er]
        let recL : Record M (Header T × E) := ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩
        rw [hrec_eq]
        have hs₁_ep : s₁L.epoch P = if P.sendsIn (esL.g.epoch P + 1) then esL.g.epoch P + 1
            else esL.g.epoch P := by rw [hs₁_ep_fn]; split <;> simp
        have hs₁_ep_other : ∀ Q, Q ≠ P → s₁L.epoch Q = esL.g.epoch Q := by
          intro Q hQ; rw [hs₁_ep_fn]; split <;> simp [Function.update_of_ne hQ]
        have hs₁_comp := hs₁_comp_imp hsync.comp_inv
        have her_rec : AuthL11.eraseSt (s₁P.record (2 + Δcka) P vpP' recL false) =
            AuthL11.eraseSt (s₁L.record (2 + Δcka) P vpL' recL false) :=
          AuthL11.eraseSt_record hs₁_er (2 + Δcka) P vpP' vpL' recL false
        have hvp_rec : ∀ Q, RelVPBucket ((s₁L.record (2 + Δcka) P vpL' recL false).epoch Q) Q
            ((s₁P.record (2 + Δcka) P vpP' recL false).st Q)
            ((s₁L.record (2 + Δcka) P vpL' recL false).st Q) := by
          intro Q; dsimp only [SM.GameState.record]
          by_cases hQ : Q = P
          · subst Q; simp only [Function.update_self, hs₁_ep]; exact hvp'
          · simp only [Function.update_of_ne hQ, hs₁_ep_other Q hQ, hs₁P_st, hs₁L_st]; exact hsync.vp_rel Q
        have htr_ep : ∀ r ∈ (s₁L.record (2 + Δcka) P vpL' recL false).trans,
            r.pos.epoch ≤ (s₁L.record (2 + Δcka) P vpL' recL false).epoch r.pos.sender ∧
              r.ct.1.1 = r.pos.epoch := by
          intro r hr; dsimp only [SM.GameState.record] at hr ⊢
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact ⟨le_rfl, by dsimp only [recL]; rw [hc_hdr, hs₁_ep]⟩
          · obtain ⟨h_le, h_eq⟩ := hsync.trans_epoch r (hs₁_trans ▸ hr')
            refine ⟨?_, h_eq⟩
            by_cases hQ : r.pos.sender = P
            · rw [hQ, hs₁_ep]; rw [hQ] at h_le; split <;> omega
            · rw [hs₁_ep_other _ hQ]; exact h_le
        by_cases hsends : P.sendsIn (esL.g.epoch P + 1) = true
        · obtain ⟨hge_some, hpl_f, hpl_t, ⟨T', k, hT', hcP_self, hcL_self⟩, hcP_other, hcL_other,
            hlcP1, hlcL1⟩ := hsends_props hsends
          have heq_other := hheq hsends
          have hmax_old : max (esL.g.epoch .A) (esL.g.epoch .B) = esL.g.epoch P :=
            AuthL11.max_epoch_eq_of_eq heq_other
          have hs₁_ep_eq : s₁L.epoch = Function.update esL.g.epoch P (esL.g.epoch P + 1) := by
            rw [hs₁_ep_fn]; simp [hsends]
          have hmax_new : max (s₁L.epoch .A) (s₁L.epoch .B) = esL.g.epoch P + 1 := by
            rw [hs₁_ep_eq, AuthL11.max_epoch_update_succ heq_other]
          have hQ_e1 : ∀ Q, s₁L.epoch Q = esL.g.epoch P + 1 → Q = P := by
            intro Q hQ; rw [hs₁_ep_eq] at hQ
            by_cases hQP : Q = P
            · exact hQP
            · rw [Function.update_of_ne hQP] at hQ
              cases Q <;> cases P <;> simp [Party.other] at hQP heq_other hQ <;> omega
          refine Or.inr ⟨rfl, ⟨hsync.abortP, hsync.abortL, her_rec, hvp_rec, hc_rel, hft1, htab1, hb1,
            hs₁_qep, AuthL11.comp_inv_record s₁L (2 + Δcka) P vpL' _ false rfl hs₁_comp, htr_ep,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            by dsimp only; rw [hlcP1, hlcL1, hsync.lc_eq],
            ?_,
            fun e he => by
              dsimp only at he; rw [hlcL1] at he
              split at he
              · injection he with he; subst he; exact hsync.epoch_le_qep P
              · exact hsync.lc_le_qep e he⟩⟩
          · intro Q hns_Q hpos_Q Tc hTc
            dsimp only [SM.GameState.record] at hns_Q hpos_Q hTc ⊢
            by_cases hQ : Q = P
            · subst Q; simp only [Function.update_self, hs₁_ep, hsends, ↓reduceIte] at hTc ⊢
              rw [hT'] at hTc; cases hTc; exact ⟨vpL'.root, k, hcL_self⟩
            · simp only [Function.update_of_ne hQ, hs₁_ep_other Q hQ, hs₁L_st] at hns_Q hpos_Q hTc ⊢
              have hne : esL.g.epoch Q ≠ esL.g.epoch P + 1 := by
                cases Q <;> cases P <;> simp [Party.other] at hQ heq_other ⊢ <;> omega
              rw [hcL_other _ hne]; exact hsync.vp_curCka Q hns_Q hpos_Q Tc hTc
          · intro r hr hpos_r Tc hTc
            dsimp only [SM.GameState.record] at hr ⊢
            rcases List.mem_cons.mp hr with rfl | hr'
            · dsimp only at hTc ⊢; rw [hc_hdr] at hTc; dsimp only at hTc
              rw [hs₁_ep, hsends]; simp only [↓reduceIte]; rw [hT'] at hTc; cases hTc
              exact ⟨vpL'.root, k, hcL_self⟩
            · have hr_mem : r ∈ esL.g.trans := hs₁_trans ▸ hr'
              have hr_le := (hsync.trans_epoch r hr_mem).1
              have hne : r.pos.epoch ≠ esL.g.epoch P + 1 := by
                cases hS : r.pos.sender <;> cases P <;>
                  simp [Party.other, hS] at heq_other hr_le ⊢ <;> omega
              rw [hcL_other _ hne]; exact hsync.trans_cache r hr_mem hpos_r Tc hTc
          · intro Q; dsimp only [SM.GameState.record]; rw [hs₁_ep_eq]
            cases Q <;> cases P <;> simp [Party.other] at heq_other ⊢ <;> omega
          · intro Q hlt_Q; dsimp only [SM.GameState.record] at hlt_Q ⊢; rw [hs₁_ep_eq] at hlt_Q ⊢
            by_cases hQ : Q = P
            · subst Q; simp only [Function.update_self]; exact hsends
            · cases Q <;> cases P <;> simp [Party.other] at hQ heq_other hlt_Q <;> omega
          · intro Q1 Q2 heq_ep; dsimp only [SM.GameState.record] at heq_ep ⊢
            have hQ12 : Q1 = Q2 := by
              rw [hs₁_ep_eq] at heq_ep
              cases Q1 <;> cases Q2 <;> cases P <;> simp [Party.other] at heq_other heq_ep ⊢ <;> omega
            subst hQ12; rfl
          · intro Q Tc σc k0 hc_eq; dsimp only [SM.GameState.record] at hc_eq ⊢
            by_cases hQ : Q = P
            · subst Q; simp only [Function.update_self]; rw [hs₁_ep, hsends] at hc_eq
              simp only [↓reduceIte] at hc_eq; rw [hcL_self] at hc_eq; injection hc_eq with hc_eq
              exact (Prod.mk.inj (Prod.mk.inj hc_eq).2).1.symm
            · simp only [Function.update_of_ne hQ, hs₁L_st]; rw [hs₁_ep_other Q hQ] at hc_eq
              have hne : esL.g.epoch Q ≠ esL.g.epoch P + 1 := by
                cases Q <;> cases P <;> simp [Party.other] at hQ heq_other ⊢ <;> omega
              rw [hcL_other _ hne] at hc_eq; exact hsync.cache_rootL Q Tc σc k0 hc_eq
          · intro hcr1_none Q Tc σp k0 hc_eq
            dsimp only [SM.GameState.record] at hcr1_none hc_eq ⊢
            have hcr0_none : esP.h.corrRoot = none := by
              cases hpl_s1 : postLeak tL s₁L
              · have hpl0 : postLeak tL esL.g = false := Bool.eq_false_iff.mpr fun ht => by
                  rw [postLeak_epMgmt ht h2] at hpl_s1; cases hpl_s1
                exact Option.not_isSome_iff_eq_none.mp fun hcr => by
                  rw [hsync.corrRoot_pl hcr] at hpl0; cases hpl0
              · rcases (hpl_t hpl_s1).2 with hcr_eq | ⟨hcr0, _⟩
                · exact hcr_eq.symm.trans hcr1_none
                · exact hcr0
            by_cases hQ : Q = P
            · subst Q; simp only [Function.update_self]; rw [hs₁_ep, hsends] at hc_eq
              simp only [↓reduceIte] at hc_eq; rw [hcP_self] at hc_eq; injection hc_eq with hc_eq
              exact (Prod.mk.inj (Prod.mk.inj hc_eq).2).1
            · simp only [Function.update_of_ne hQ, hs₁P_st]; rw [hs₁_ep_other Q hQ] at hc_eq
              have hne : esL.g.epoch Q ≠ esL.g.epoch P + 1 := by
                cases Q <;> cases P <;> simp [Party.other] at hQ heq_other ⊢ <;> omega
              rw [hcP_other _ hne] at hc_eq; exact hsync.cache_rootP_none hcr0_none Q Tc σp k0 hc_eq
          · intro hcr1_some; dsimp only [SM.GameState.record] at hcr1_some ⊢
            cases hpl_s1 : postLeak tL s₁L
            · rw [(hpl_f hpl_s1).1] at hcr1_some; cases hcr1_some
            · exact hpl_s1
          · intro eC σC hcr1_eq; dsimp only [SM.GameState.record] at hcr1_eq ⊢
            have hpl_s1 : postLeak tL s₁L = true := by
              cases hp : postLeak tL s₁L
              · rw [(hpl_f hp).1] at hcr1_eq; cases hcr1_eq
              · rfl
            rw [hmax_new]
            rcases (hpl_t hpl_s1).2 with hcr_eq | ⟨_, hcr_new⟩
            · rw [hcr_eq] at hcr1_eq
              obtain ⟨heC_le, heC_root, heC_cache⟩ := hsync.corrRoot_rel eC σC hcr1_eq
              rw [hmax_old] at heC_le
              refine ⟨by omega, fun Q hQ_ep => ?_, fun Tc σl k0 hc_eq => ?_⟩
              · have hQP : Q ≠ P := by intro rfl; rw [hs₁_ep, hsends] at hQ_ep; simp at hQ_ep; omega
                simp only [Function.update_of_ne hQP, hs₁L_st]
                rw [hs₁_ep_other Q hQP] at hQ_ep; exact heC_root Q hQ_ep
              · rw [hcL_other eC (by omega)] at hc_eq; exact heC_cache Tc σl k0 hc_eq
            · rw [hcr_new] at hcr1_eq; injection hcr1_eq with hpair
              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              refine ⟨by omega, fun Q hQ_ep => ?_, fun Tc σl k0 hc_eq => ?_⟩
              · have hQP : Q ≠ P := by intro rfl; rw [hs₁_ep, hsends] at hQ_ep; simp at hQ_ep
                simp only [Function.update_of_ne hQP, hs₁L_st]
                rw [hs₁_ep_other Q hQP] at hQ_ep; exact hsync.same_epoch_rootL P Q hQ_ep.symm
              · rw [hcL_other _ (by omega)] at hc_eq
                exact (hsync.cache_rootL P Tc σl k0 hc_eq).symm
          · intro Q hge_t; dsimp only [SM.GameState.record] at hge_t ⊢
            by_cases hQ : Q = P
            · subst Q; rw [hs₁_ep, hsends] at hge_t; simp only [↓reduceIte] at hge_t
              simp only [Function.update_self]; exact hge_some hge_t
            · simp only [Function.update_of_ne hQ, hs₁P_st, hs₁L_st]
              rw [hs₁_ep_other Q hQ] at hge_t; exact hsync.root_ge_t Q hge_t
          · intro e' hge_t Tc σc k0 hc_eq
            dsimp only at hc_eq ⊢
            by_cases he' : e' = esL.g.epoch P + 1
            · subst he'; rw [hcL_self] at hc_eq; injection hc_eq with hc_eq
              rcases Prod.mk.inj hc_eq with ⟨rfl, hrest⟩
              rcases Prod.mk.inj hrest with ⟨rfl, _⟩
              exact ⟨k, by rw [hcP_self, hge_some hge_t]⟩
            · rw [hcL_other e' he'] at hc_eq; rw [hcP_other e' he']
              exact hsync.cache_ge_t e' hge_t Tc σc k0 hc_eq
          · intro Q hge hlt his; dsimp only [SM.GameState.record] at hge hlt his ⊢
            cases hpl_s1 : postLeak tL s₁L
            · by_cases hQ : Q = P
              · subst Q; simp only [Function.update_self] at his
                rw [hs₁_ep, hsends] at hge hlt; simp only [↓reduceIte] at hge hlt
                have hnlt : ¬ (esL.g.epoch P + 1 < healEpoch tL) := by omega
                simp [((hpl_f hpl_s1).2 hlt).1, hnlt] at his
              · simp only [Function.update_of_ne hQ, hs₁P_st] at his; rw [hs₁_ep_other Q hQ] at hge hlt
                have := postLeak_epMgmt (hsync.root_ge_tH_lt_t_pl Q hge hlt his) h2
                rw [hpl_s1] at this; cases this
            · exact hpl_s1
          · intro hcr1_none Q0 hge his
            dsimp only [SM.GameState.record] at hcr1_none hge his ⊢
            have hvpP_some : vpP'.root = some vpL'.root := by
              by_cases ht_le_e1 : t ≤ esL.g.epoch P + 1
              · exact hge_some ht_le_e1
              · have he1_lt : esL.g.epoch P + 1 < t := by omega
                have hpl_s1 : postLeak tL s₁L = true := by
                  cases hp : postLeak tL s₁L
                  · by_cases hQ0 : Q0 = P
                    · subst Q0; simp only [Function.update_self] at his
                      rw [hs₁_ep, hsends] at hge; simp only [↓reduceIte] at hge
                      have hnlt : ¬ (esL.g.epoch P + 1 < healEpoch tL) := by omega
                      simp [((hpl_f hp).2 he1_lt).1, hnlt] at his
                    · simp only [Function.update_of_ne hQ0, hs₁P_st] at his
                      rw [hs₁_ep_other Q0 hQ0] at hge
                      have hQ0_lt : esL.g.epoch Q0 < t := by
                        have : esL.g.epoch Q0 ≤ max (esL.g.epoch .A) (esL.g.epoch .B) := by
                          cases Q0 <;> [exact Nat.le_max_left _ _; exact Nat.le_max_right _ _]
                        omega
                      have := postLeak_epMgmt (hsync.root_ge_tH_lt_t_pl Q0 hge hQ0_lt his) h2
                      rw [hp] at this; cases this
                  · rfl
                exact (hpl_t hpl_s1).1
            rw [hmax_new]
            refine ⟨fun Q hQ => ?_, fun Tc σl k0 hc_eq => ?_⟩
            · rw [hQ_e1 Q hQ]; simp only [Function.update_self]; exact hvpP_some
            · rw [hcL_self] at hc_eq; injection hc_eq with hc_eq
              rcases Prod.mk.inj hc_eq with ⟨rfl, hrest⟩
              rcases Prod.mk.inj hrest with ⟨rfl, _⟩
              exact ⟨k, by rw [hcP_self, hvpP_some]⟩
          · intro Q hQ_max; dsimp only [SM.GameState.record] at hQ_max ⊢
            rw [hmax_new] at hQ_max ⊢; rw [hQ_e1 Q hQ_max]; simp only [Function.update_self]
            by_cases ht_le_e1 : t ≤ esL.g.epoch P + 1
            · exact Or.inl (hge_some ht_le_e1)
            · have he1_lt : esL.g.epoch P + 1 < t := by omega
              cases hpl_s1 : postLeak tL s₁L
              · have hcr_n := (hpl_f hpl_s1).1
                obtain ⟨hvpP_r, hsp_σ⟩ := (hpl_f hpl_s1).2 he1_lt
                by_cases hlt : esL.g.epoch P + 1 < healEpoch tL
                · exact Or.inl (by simp [hvpP_r, hlt])
                · exact Or.inr (Or.inr ⟨by simp [hvpP_r, hlt], hcr_n, hsp_σ.symm⟩)
              · exact Or.inl (hpl_t hpl_s1).1
          · intro Tc σc k0 hc_max; dsimp only [SM.GameState.record] at hc_max ⊢
            rw [hmax_new] at hc_max ⊢; rw [hcL_self] at hc_max; injection hc_max with hc_max
            rcases Prod.mk.inj hc_max with ⟨rfl, hrest⟩
            rcases Prod.mk.inj hrest with ⟨rfl, _⟩
            by_cases ht_le_e1 : t ≤ esL.g.epoch P + 1
            · exact Or.inl ⟨k, by rw [hcP_self, hge_some ht_le_e1]⟩
            · have he1_lt : esL.g.epoch P + 1 < t := by omega
              cases hpl_s1 : postLeak tL s₁L
              · have hcr_n := (hpl_f hpl_s1).1
                obtain ⟨hvpP_r, hsp_σ⟩ := (hpl_f hpl_s1).2 he1_lt
                by_cases hlt : esL.g.epoch P + 1 < healEpoch tL
                · exact Or.inl ⟨k, by rw [hcP_self]; simp [hvpP_r, hlt]⟩
                · exact Or.inr (Or.inr ⟨hcr_n, hsp_σ.symm⟩)
              · exact Or.inl ⟨k, by rw [hcP_self, (hpl_t hpl_s1).1]⟩
          · intro hlt_max hpl_s1; dsimp only [SM.GameState.record] at hlt_max hpl_s1
            rw [hmax_new] at hlt_max
            have hsp_σ := ((hpl_f hpl_s1).2 hlt_max).2
            refine ⟨fun Q hQ => ?_, fun Tc σc k0 hc => ?_⟩
            · dsimp only [SM.GameState.record] at hQ ⊢; rw [hmax_new] at hQ
              rw [hQ_e1 Q hQ]; simp only [Function.update_self]; exact hsp_σ.symm
            · dsimp only [SM.GameState.record] at hc; rw [hmax_new, hcL_self] at hc
              injection hc with hc
              exact (Prod.mk.inj (Prod.mk.inj hc).2).1.symm.trans hsp_σ.symm
          · intro hpl_s1; dsimp only [SM.GameState.record, postLeak] at hpl_s1 ⊢
            change postLeak tL s₁L = false at hpl_s1
            have hpl0 : postLeak tL esL.g = false := Bool.eq_false_iff.mpr fun ht => by
              rw [postLeak_epMgmt ht h2] at hpl_s1; cases hpl_s1
            rw [hlcP1, hpl_s1]; simp only [Bool.false_and]
            exact hsync.pl_false_lc_none hpl0
        · have hns : P.sendsIn (esL.g.epoch P + 1) = false := Bool.eq_false_iff.mpr hsends
          obtain ⟨hhP1, hsp_eq, hhL1, hvpP_r, hvpL_r, hcur_eq⟩ := hns_props hns
          dsimp only at hhP1 hsp_eq hhL1; subst hhP1 hsp_eq hhL1
          have hs₁L_eq : s₁L = esL.g := postLeak_epMgmt_of_sendsIn_false hns h2
          subst hs₁L_eq
          have hrP_rec : ∀ Q, ((s₁P.record (2 + Δcka) P vpP' recL false).st Q).root =
              (esP.g.st Q).root := by
            intro Q; dsimp only [SM.GameState.record]
            by_cases hQ : Q = P
            · subst Q; simp only [Function.update_self, hvpP_r]
            · simp only [Function.update_of_ne hQ, hs₁P_st]
          have hrL_rec : ∀ Q, ((esL.g.record (2 + Δcka) P vpL' recL false).st Q).root =
              (esL.g.st Q).root := by
            intro Q; dsimp only [SM.GameState.record]
            by_cases hQ : Q = P
            · subst Q; simp only [Function.update_self, hvpL_r]
            · simp only [Function.update_of_ne hQ]
          refine Or.inr ⟨rfl, ⟨hsync.abortP, hsync.abortL, her_rec, hvp_rec, hc_rel, hft1, htab1, hb1,
            hs₁_qep, AuthL11.comp_inv_record esL.g (2 + Δcka) P vpL' _ false rfl hs₁_comp, htr_ep,
            ?_, ?_, hsync.epoch_le, hsync.epoch_sends,
            fun Q1 Q2 heq => by dsimp only at heq ⊢; rw [hrL_rec Q1, hrL_rec Q2]; exact hsync.same_epoch_rootL Q1 Q2 heq,
            fun Q Tc σc k0 hc => by dsimp only at hc ⊢; rw [hrL_rec Q]; exact hsync.cache_rootL Q Tc σc k0 hc,
            fun hcr Q Tc σp k0 hc => by dsimp only at hcr hc ⊢; rw [hrP_rec Q]; exact hsync.cache_rootP_none hcr Q Tc σp k0 hc,
            hsync.corrRoot_pl,
            fun eC σC hcr => by
              obtain ⟨h1, h2, h3⟩ := hsync.corrRoot_rel eC σC hcr
              exact ⟨h1, fun Q hQ => by dsimp only at hQ ⊢; rw [hrL_rec Q]; exact h2 Q hQ, h3⟩,
            fun Q hge_t => by dsimp only at hge_t ⊢; rw [hrP_rec Q, hrL_rec Q]; exact hsync.root_ge_t Q hge_t,
            hsync.cache_ge_t,
            fun Q hge hlt his => by dsimp only at hge hlt his ⊢; rw [hrP_rec Q] at his; exact hsync.root_ge_tH_lt_t_pl Q hge hlt his,
            fun hcr Q0 hge his => by
              dsimp only at hcr hge his ⊢; rw [hrP_rec Q0] at his
              obtain ⟨hm1, hm2⟩ := hsync.some_mono_max hcr Q0 hge his
              exact ⟨fun Q hQ => by rw [hrP_rec Q, hrL_rec Q]; exact hm1 Q hQ, hm2⟩,
            fun Q hQ => by dsimp only at hQ ⊢; rw [hrP_rec Q, hrL_rec Q]; exact hsync.root_max Q hQ,
            hsync.cache_max,
            fun hlt_max hpl => by
              obtain ⟨hp1, hp2⟩ := hsync.pl_false_max_lt_t hlt_max hpl
              exact ⟨fun Q hQ => by dsimp only at hQ ⊢; rw [hrL_rec Q]; exact hp1 Q hQ, hp2⟩,
            hsync.lc_eq, hsync.pl_false_lc_none, hsync.lc_le_qep⟩⟩
          · intro Q hns_Q hpos_Q Tc hTc; dsimp only [SM.GameState.record] at hns_Q hpos_Q hTc ⊢
            by_cases hQ : Q = P
            · subst Q; simp only [Function.update_self] at hTc
              rw [hcur_eq] at hTc; exact hsync.vp_curCka P hns hpos_Q Tc hTc
            · simp only [Function.update_of_ne hQ] at hTc
              exact hsync.vp_curCka Q hns_Q hpos_Q Tc hTc
          · intro r hr hpos_r Tc hTc; dsimp only [SM.GameState.record] at hr ⊢
            rcases List.mem_cons.mp hr with rfl | hr'
            · dsimp only at hpos_r hTc ⊢; rw [hc_hdr] at hTc; dsimp only at hTc
              rw [hcur_eq] at hTc; exact hsync.vp_curCka P hns hpos_r Tc hTc
            · exact hsync.trans_cache r hr' hpos_r Tc hTc

theorem leComp_deliverE_topGen
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {hkP : Hooks (PRFPRNG.spec Sig I K) (PRNGBucketState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS}
    {hkL : Hooks AuthL11.nilSpec (LocalBucketState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    (arg : Party × (Header T × E))
    {esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)}
    {sp : PRFPRNG.GameState Sig I K}
    {esL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hcommitP : ∀ s P old new pos es, (commitE hkP s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hcommitL : ∀ s P old new pos es, (commitE hkL s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hvRecv : ∀ r, AuthL11.LeComp (VRecvRelBucketGen t (esL.g.epoch arg.1) arg.1 arg.2
        (esP.g.st arg.1) (esL.g.st arg.1) esP.h sp esL.h)
      ((simulateQ (AuthL11.pImpl prng) ((vRecv hkP esP.g arg.1 (esP.g.st arg.1) arg.2 (some r)).run esP.h)).run sp)
      (simulateQ AuthL11.lImpl ((vRecv hkL esL.g arg.1 (esL.g.st arg.1) arg.2 (some r)).run esL.h))) :
    AuthL11.LeComp (StepRelTopRaw prng Δcka qep tL t)
      ((simulateQ (AuthL11.pImpl prng)
        ((deliverE hkP fs.maxSkip (bucketAuthCfg Δcka tL par) arg).run esP)).run sp)
      (simulateQ AuthL11.lImpl
        ((deliverE hkL fs.maxSkip (bucketAuthCfg Δcka tL par) arg).run esL)) := by
  rcases arg with ⟨P, c⟩; unfold deliverE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [hsync.abortP, hsync.abortL, AuthL11.eraseSt_win hsync.g_eq, AuthL11.eraseSt_inTransit hsync.g_eq]
  by_cases habw : (false || esL.g.win) = true
  · simp only [habw, ↓reduceIte, StateT.run_pure, simulateQ_pure]; exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    cases htr : esL.g.inTransit P.other c with
    | none => simp only [StateT.run_pure, simulateQ_pure]; exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    | some r =>
      have hr_mem : r ∈ esL.g.trans ∧ r.pos.sender = P.other ∧ r.ct = c := by
        unfold SM.GameState.inTransit at htr
        have hfind := List.find?_some htr
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfind
        exact ⟨List.mem_of_find?_eq_some htr, hfind.1, hfind.2⟩
      have hmust_eq : esP.g.mustBeCorrect fs.maxSkip P r = esL.g.mustBeCorrect fs.maxSkip P r := by
        simp [SM.GameState.mustBeCorrect, AuthL11.eraseSt_comp hsync.g_eq,
          AuthL11.eraseSt_maxAcc hsync.g_eq]
      simp only [hmust_eq, StateT.run_bind, AuthL11.run_liftH, simulateQ_bind, bind_assoc]
      refine (hvRecv r).bind ?_
      rintro ⟨⟨res_vrP, hP1⟩, sp1⟩ ⟨res_vrL, hL1⟩ hvr
      rcases hvr with hnone | ⟨hP_none, hL_none, hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1, hft1, htab1⟩ |
        ⟨vpP', vpL', i', m', hP_some, hL_some, htle, hns, hvp', hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1,
          hft1, htab1, hroot_le, hnew_hit⟩
      · dsimp only at hnone; subst hnone
        simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
        exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      · dsimp only at hP_none hL_none; subst hP_none hL_none
        simp only [StateT.run_pure, simulateQ_pure, pure_bind]
        have hs1 := syncTopRaw_h_step hsync hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1
        by_cases hmust : ((bucketAuthCfg Δcka tL par : SM.Config M).deliverWin &&
            esL.g.mustBeCorrect fs.maxSkip P r) = true
        · simp only [hmust, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind,
            StateT.run_pure, simulateQ_pure]
          exact AuthL11.LeComp.pure (Or.inr ⟨rfl, syncTopRaw_set_win hs1⟩)
        · simp only [hmust, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
          exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hs1⟩)
      · dsimp only at hP_some hL_some; subst hP_some hL_some
        simp only [pure_bind, StateT.run_bind, hcommitP, hcommitL, StateT.run_pure, StateT.run_modify, simulateQ_pure]
        rw [AuthL11.eraseSt_chall hsync.g_eq]
        have hr_ep := hsync.trans_epoch r hr_mem.1
        have hr_pos_ep : r.pos.epoch = c.1.1 := by rw [← hr_ep.2, hr_mem.2.2]
        have hs_acc := syncTopRaw_of_vRecv_accept hsync hr_pos_ep htle hns hvp'
          hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1 hroot_le hnew_hit (fun hnew => by
            refine ⟨by rw [← hr_pos_ep, ← hr_mem.2.1]; exact hr_ep.1, fun tn0 htn0 => ?_⟩
            have hct2 : r.ct.1.2 = some tn0 := by rw [hr_mem.2.2]; exact htn0
            rw [← hnew, ← hr_pos_ep]
            exact hsync.trans_cache r hr_mem.1 (by omega) tn0 hct2)
        by_cases hwin_cond : (((bucketAuthCfg Δcka tL par : SM.Config M).deliverWin &&
            esL.g.mustBeCorrect fs.maxSkip P r) &&
            !decide ((c.1.1, i', m') = (r.pos.epoch, r.pos.idx, r.msg))) = true
        · simp only [hwin_cond, ↓reduceIte]
          exact AuthL11.LeComp.pure (Or.inr ⟨rfl, syncTopRaw_set_win hs_acc⟩)
        · simp only [hwin_cond, Bool.false_eq_true, ↓reduceIte]
          exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hs_acc⟩)

theorem leComp_injectE_topGen
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {hkP : Hooks (PRFPRNG.spec Sig I K) (PRNGBucketState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS}
    {hkL : Hooks AuthL11.nilSpec (LocalBucketState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    (arg : Party × (Header T × E))
    {esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)}
    {sp : PRFPRNG.GameState Sig I K}
    {esL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hcommitP : ∀ s P old new pos es, (commitE hkP s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hcommitL : ∀ s P old new pos es, (commitE hkL s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hvRecv : AuthL11.LeComp (VRecvRelBucketGen t (esL.g.epoch arg.1) arg.1 arg.2
        (esP.g.st arg.1) (esL.g.st arg.1) esP.h sp esL.h)
      ((simulateQ (AuthL11.pImpl prng) ((vRecv hkP esP.g arg.1 (esP.g.st arg.1) arg.2 none).run esP.h)).run sp)
      (simulateQ AuthL11.lImpl ((vRecv hkL esL.g arg.1 (esL.g.st arg.1) arg.2 none).run esL.h))) :
    AuthL11.LeComp (StepRelTopRaw prng Δcka qep tL t)
      ((simulateQ (AuthL11.pImpl prng)
        ((injectE hkP (2 + Δcka) qep (bucketAuthCfg Δcka tL par) arg).run esP)).run sp)
      (simulateQ AuthL11.lImpl
        ((injectE hkL (2 + Δcka) qep (bucketAuthCfg Δcka tL par) arg).run esL)) := by
  rcases arg with ⟨P, c⟩; unfold injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [hsync.abortP, hsync.abortL, AuthL11.eraseSt_win hsync.g_eq,
    AuthL11.eraseSt_inTransit hsync.g_eq, AuthL11.eraseSt_safeInj hsync.g_eq]
  by_cases hguard : (false || esL.g.win || (esL.g.inTransit P.other c).isSome ||
      !esL.g.safeInj (2 + Δcka)) = true
  · simp only [hguard, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, AuthL11.run_liftH, simulateQ_bind, bind_assoc]
    have hsafe : esL.g.safeInj (2 + Δcka) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hguard
      exact Bool.eq_true_of_not_eq_false hguard.2
    refine hvRecv.bind ?_
    rintro ⟨⟨res_vrP, hP1⟩, sp1⟩ ⟨res_vrL, hL1⟩ hvr
    rcases hvr with hnone | ⟨hP_none, hL_none, hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1, hft1, htab1⟩ |
      ⟨vpP', vpL', i', m', hP_some, hL_some, htle, hns, hvp', hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1,
        hft1, htab1, hroot_le, hnew_hit⟩
    · dsimp only at hnone; subst hnone
      simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
      exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · dsimp only at hP_none hL_none; subst hP_none hL_none
      simp only [pure_bind, StateT.run_pure, simulateQ_pure]
      exact AuthL11.LeComp.pure (Or.inr ⟨rfl, syncTopRaw_h_step hsync hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1⟩)
    · dsimp only at hP_some hL_some; subst hP_some hL_some
      simp only [StateT.run_pure, simulateQ_pure, pure_bind]
      have hs1 := syncTopRaw_h_step hsync hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1
      by_cases hqep : qep + 1 < c.1.1
      · simp only [hqep, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hs1⟩)
      · simp only [hqep, ↓reduceIte]
        rw [AuthL11.eraseSt_trivial hsync.g_eq]
        by_cases htriv : esL.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
        · have hne_e1 : c.1.1 ≠ esL.g.epoch P + 1 := by
            intro heq; rw [heq] at htriv
            have htf := AuthL11.trivial_false_of_safeInj esL.g (2 + Δcka) P i' hsafe hsync.comp_inv
            rw [htf] at htriv; cases htriv
          simp only [htriv, ↓reduceIte, StateT.run_bind, hcommitP, hcommitL, StateT.run_pure,
            StateT.run_modify, pure_bind, simulateQ_pure]
          exact AuthL11.LeComp.pure (Or.inr ⟨rfl,
            syncTopRaw_of_vRecv_accept hsync rfl htle hns hvp' hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1
              hroot_le hnew_hit (fun heq => False.elim (hne_e1 heq))⟩)
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
          by_cases hfull : (bucketAuthCfg Δcka tL par : SM.Config M).injectFull c.1.1 = true
          · simp only [hfull, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind,
              StateT.run_pure, simulateQ_pure]
            exact AuthL11.LeComp.pure (Or.inr ⟨rfl, syncTopRaw_set_win hs1⟩)
          · simp only [hfull, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
            exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hs1⟩)

theorem leComp_deliverForgeE_topGen
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {hkP : Hooks (PRFPRNG.spec Sig I K) (PRNGBucketState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS}
    {hkL : Hooks AuthL11.nilSpec (LocalBucketState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    (arg : Party × (Header T × E) × (Header T × E))
    {esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)}
    {sp : PRFPRNG.GameState Sig I K}
    {esL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hcommitP : ∀ s P old new pos es, (commitE hkP s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hcommitL : ∀ s P old new pos es, (commitE hkL s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hvRecv : AuthL11.LeComp (VRecvRelBucketGen t (esL.g.epoch arg.1) arg.1 arg.2.2
        (esP.g.st arg.1) (esL.g.st arg.1) esP.h sp esL.h)
      ((simulateQ (AuthL11.pImpl prng) ((vRecv hkP esP.g arg.1 (esP.g.st arg.1) arg.2.2 none).run esP.h)).run sp)
      (simulateQ AuthL11.lImpl ((vRecv hkL esL.g arg.1 (esL.g.st arg.1) arg.2.2 none).run esL.h))) :
    AuthL11.LeComp (StepRelTopRaw prng Δcka qep tL t)
      ((simulateQ (AuthL11.pImpl prng)
        ((deliverForgeE hkP (2 + Δcka) qep (bucketAuthCfg Δcka tL par) arg).run esP)).run sp)
      (simulateQ AuthL11.lImpl
        ((deliverForgeE hkL (2 + Δcka) qep (bucketAuthCfg Δcka tL par) arg).run esL)) := by
  rcases arg with ⟨P, c, c'⟩; unfold deliverForgeE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [hsync.abortP, hsync.abortL, AuthL11.eraseSt_win hsync.g_eq,
    AuthL11.eraseSt_inTransit hsync.g_eq, AuthL11.eraseSt_comp hsync.g_eq]
  by_cases habw : (false || esL.g.win) = true
  · simp only [habw, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    cases htr : esL.g.inTransit P.other c with
    | none =>
      simp only [StateT.run_pure, simulateQ_pure]
      exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    | some r =>
      rw [AuthL11.eraseSt_inTransit hsync.g_eq]
      by_cases hrej : ((esL.g.inTransit P.other c').isSome || esL.g.comp.contains r.pos ||
          (c.1 != c'.1)) = true
      · simp only [hrej, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hsync⟩)
      · simp only [hrej, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, AuthL11.run_liftH, simulateQ_bind, bind_assoc]
        have hhdr_eq : c.1 = c'.1 := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hrej
          exact hrej.2
        have hr_mem : r ∈ esL.g.trans ∧ r.pos.sender = P.other ∧ r.ct = c := by
          unfold SM.GameState.inTransit at htr
          have hfind := List.find?_some htr
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfind
          exact ⟨List.mem_of_find?_eq_some htr, hfind.1, hfind.2⟩
        refine hvRecv.bind ?_
        rintro ⟨⟨res_vrP, hP1⟩, sp1⟩ ⟨res_vrL, hL1⟩ hvr
        rcases hvr with hnone | ⟨hP_none, hL_none, hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1, hft1, htab1⟩ |
          ⟨vpP', vpL', i', m', hP_some, hL_some, htle, hns, hvp', hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1,
            hft1, htab1, hroot_le, hnew_hit⟩
        · dsimp only at hnone; subst hnone
          simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
          exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · dsimp only at hP_none hL_none; subst hP_none hL_none
          simp only [pure_bind, StateT.run_pure, simulateQ_pure]
          exact AuthL11.LeComp.pure (Or.inr ⟨rfl, syncTopRaw_h_step hsync hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1⟩)
        · dsimp only at hP_some hL_some; subst hP_some hL_some
          simp only [StateT.run_pure, simulateQ_pure, pure_bind]
          have hs1 := syncTopRaw_h_step hsync hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1
          by_cases hbad_ep : (decide (qep + 1 < c'.1.1) || (c'.1.1 != r.pos.epoch)) = true
          · simp only [hbad_ep, ↓reduceIte, StateT.run_pure, simulateQ_pure]
            exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hs1⟩)
          · simp only [hbad_ep, Bool.false_eq_true, ↓reduceIte]
            rw [AuthL11.eraseSt_trivial hsync.g_eq]
            by_cases htriv : esL.g.trivial (2 + Δcka) ⟨P.other, c'.1.1, i'⟩ = true
            · simp only [htriv, ↓reduceIte, StateT.run_bind, hcommitP, hcommitL, StateT.run_pure,
                StateT.run_modify, pure_bind, simulateQ_pure]
              have hr_ep := hsync.trans_epoch r hr_mem.1
              have hc'_ep : c'.1.1 = r.pos.epoch := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hbad_ep
                exact hbad_ep.2
              exact AuthL11.LeComp.pure (Or.inr ⟨rfl,
                syncTopRaw_of_vRecv_accept hsync rfl htle hns hvp' hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1
                  hroot_le hnew_hit (fun hnew => by
                    refine ⟨by rw [hc'_ep, ← hr_mem.2.1]; exact hr_ep.1, fun tn0 htn0 => ?_⟩
                    have hct2 : r.ct.1.2 = some tn0 := by rw [hr_mem.2.2, hhdr_eq]; exact htn0
                    rw [← hnew, hc'_ep]
                    exact hsync.trans_cache r hr_mem.1 (by omega) tn0 hct2)⟩)
            · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
              by_cases hfull : (bucketAuthCfg Δcka tL par : SM.Config M).injectFull c'.1.1 = true
              · simp only [hfull, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind,
                  StateT.run_pure, simulateQ_pure]
                exact AuthL11.LeComp.pure (Or.inr ⟨rfl, syncTopRaw_set_win hs1⟩)
              · simp only [hfull, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
                exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hs1⟩)

end TopHooks
end CryptoGames.SM.Construction.DeliverForge
