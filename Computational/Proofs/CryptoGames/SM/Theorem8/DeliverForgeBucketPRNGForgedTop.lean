/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGHop2TopHooks
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS
import VCVio.OracleComp.EvalDist.Measure

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec ENNReal MeasureTheory
open CryptoGames CryptoGames.CKA CryptoGames.PRFPRNG CryptoGames.FSAEAD CryptoGames.SM
open CryptoGames.SM.Engine CryptoGames.SM.Construction

namespace CryptoGames.SM.Construction.DeliverForge

section ForgedTopCoupling

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}

private theorem isHonestHdr_eq_of_relCacheBucket [DecidableEq T]
    {hP : PRNGBucketState T Sig K I} {hL : LocalBucketState T Sig K I}
    (hc : ∀ e, RelCacheBucket (hP.cache e) (hL.cache e)) (hdr : Header T) :
    isHonestHdrPRNGBucket hP hdr = isHonestHdrLocalBucket hL hdr := by
  unfold isHonestHdrPRNGBucket isHonestHdrLocalBucket
  rcases hc hdr.1 with ⟨hcP, hcL⟩ | ⟨Tc, σp, σl, k, hcP, hcL, _⟩ <;>
    cases hdr.2 <;> simp [hcP, hcL]

private theorem leComp_corrEPaperBucket_forgedTop
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (P : Party)
    {esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)}
    {sp : PRFPRNG.GameState Sig I K}
    {esL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)}
    (hsync : SyncTopRaw prng Δcka qep tL (qep + 1) esP sp esL) :
    AuthL11.LeComp (StepRelTopRaw prng Δcka qep tL (qep + 1))
      ((simulateQ (AuthL11.pImpl prng)
        ((corrEPaperBucket (hooksPRNGBucketForgedHdr cka prng fs Δcka qep tL par (qep + 1)) P).run esP)).run sp)
      (simulateQ AuthL11.lImpl
        ((corrEPaperBucket (hooksLocalBucketForgedHdr cka prng fs Δcka qep tL par) P).run esL)) := by
  unfold corrEPaperBucket; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [hsync.abortP, hsync.abortL, AuthL11.eraseSt_win hsync.g_eq,
    AuthL11.eraseSt_corrAllowedPaper hsync.g_eq P]
  by_cases hguard : (false || esL.g.win || !esL.g.corrAllowedPaper P) = true
  · simp only [hguard, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hac_er := AuthL11.eraseSt_afterCorr hsync.g_eq P
    have hvp := hsync.vp_rel P
    have hep_eq : esP.g.epoch = esL.g.epoch := AuthL11.eraseSt_epoch hsync.g_eq
    have hps_eq : realParty (esP.g.st P) (esP.g.st P).γ (esL.g.st P).root (esP.g.st P).vS (esP.g.st P).vR =
        realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root (esL.g.st P).vS (esL.g.st P).vR := by
      dsimp only [realParty]
      rw [hvp.id_P, hvp.id_L, hvp.γ_eq, hvp.Tcur_eq, hvp.tcur_P, hvp.tcur_L, hvp.vS_eq, funext hvp.vR_eq]
    have hcomp_ac := AuthL11.comp_inv_afterCorr esL.g (2 + Δcka) (by omega) P
      (fun r hr => (hsync.trans_epoch r hr).1) hsync.comp_inv
    simp only [StateT.run_bind, AuthL11.run_liftH, simulateQ_bind, bind_assoc,
      hooksPRNGBucketForgedHdr, hooksPRNGBucketForgedHdrGen, hooksLocalBucketForgedHdr,
      pure_bind]
    rw [hvp.tcur_P, hvp.tcur_L, hep_eq]
    by_cases hlt_abort : (!(decide (esL.g.epoch P < healEpoch tL)) ||
        !(decide (max (esL.g.epoch .A) (esL.g.epoch .B) < healEpoch tL))) = true
    · simp only [hlt_abort, ↓reduceIte, StateT.run_pure, simulateQ_pure,
        pure_bind, abortE, StateT.run_bind, StateT.run_modify]
      exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · simp only [hlt_abort, Bool.false_eq_true, ↓reduceIte]
      cases hrP : (esP.g.st P).root with
      | none =>
        simp only [StateT.run_pure, simulateQ_pure, pure_bind, abortE, StateT.run_bind,
          StateT.run_modify]
        exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      | some σ =>
        have hσ_eq := hvp.root_eq σ hrP; subst hσ_eq
        simp only [StateT.run_pure, simulateQ_pure, pure_bind, StateT.run_bind, StateT.run_modify]
        have hpl_back : ∀ hpl : postLeak tL (esL.g.afterCorr P) = false, postLeak tL esL.g = false :=
          fun hpl => Bool.eq_false_iff.mpr fun ht => by rw [postLeak_afterCorr_mono ht] at hpl; cases hpl
        exact AuthL11.LeComp.pure (Or.inr ⟨congrArg some hps_eq,
          ⟨hsync.abortP, hsync.abortL, hac_er, hsync.vp_rel, hsync.cache_rel, hsync.fTable_ne,
            hsync.table_t, hsync.sp_b, hsync.epoch_le_qep, hcomp_ac,
            hsync.trans_epoch, hsync.vp_curCka, hsync.trans_cache, hsync.epoch_le, hsync.epoch_sends,
            hsync.same_epoch_rootL, hsync.cache_rootL, hsync.cache_rootP_none,
            fun hcr => postLeak_afterCorr_mono (hsync.corrRoot_pl hcr), hsync.corrRoot_rel,
            hsync.root_ge_t, hsync.cache_ge_t,
            fun Q hge hlt his => postLeak_afterCorr_mono (hsync.root_ge_tH_lt_t_pl Q hge hlt his),
            hsync.some_mono_max, hsync.root_max, hsync.cache_max,
            fun hlt hpl => hsync.pl_false_max_lt_t hlt (hpl_back hpl),
            hsync.lc_eq, fun hpl => hsync.pl_false_lc_none (hpl_back hpl), hsync.lc_le_qep⟩⟩)

private theorem leComp_implEDFPaperBucketRaw_forgedTop
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (htH : healEpoch tL ≤ qep + 1)
    (q : (AuthL11.SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    {esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)}
    {sp : PRFPRNG.GameState Sig I K}
    {esL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)}
    (hsync : SyncTopRaw prng Δcka qep tL (qep + 1) esP sp esL) :
    AuthL11.LeComp (StepRelTopRaw prng Δcka qep tL (qep + 1))
      ((simulateQ (AuthL11.pImpl prng) ((implEDFPaperBucketRaw
        (hooksPRNGBucketForgedHdr cka prng fs Δcka qep tL par (qep + 1))
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) q).run esP)).run sp)
      (simulateQ AuthL11.lImpl ((implEDFPaperBucketRaw
        (hooksLocalBucketForgedHdr cka prng fs Δcka qep tL par)
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) q).run esL)) := by
  have hvRecv_forged : ∀ (P : Party) (c : Header T × E) (rec : Option (SM.Record M (Header T × E))),
      AuthL11.LeComp (VRecvRelBucketGen (qep + 1) (esL.g.epoch P) P c
          (esP.g.st P) (esL.g.st P) esP.h sp esL.h)
        ((simulateQ (AuthL11.pImpl prng)
          ((vRecv (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par (qep + 1))
            esP.g P (esP.g.st P) c rec).run esP.h)).run sp)
        (simulateQ AuthL11.lImpl
          ((vRecv (hooksLocalBucket cka prng fs Δcka qep tL par)
            esL.g P (esL.g.st P) c rec).run esL.h)) := fun P c rec =>
    leComp_vRecvBucketForged cka prng fs Δcka qep tL par (eraseSt_postLeak hsync.g_eq)
      (hsync.vp_rel P) hsync.cache_rel hsync.fTable_ne hsync.table_t hsync.sp_b
      (hsync.epoch_le_qep P) hsync.corrRoot_pl
      (fun eC σC hcr => (hsync.corrRoot_rel eC σC hcr).2.2)
      (fun _ s hres => resolveCorrRoot_eq_of_syncTopRaw hsync P s hres)
      (fun hpl0 heq_qep => by
        have hA := hsync.epoch_le_qep .A; have hB := hsync.epoch_le_qep .B
        have hmax : esL.g.epoch P = max (esL.g.epoch .A) (esL.g.epoch .B) := by cases P <;> omega
        exact ((hsync.pl_false_max_lt_t (by omega) hpl0).1 P hmax).symm)
  rcases q with n | (((((arg | arg) | arg) | arg) | P) | df)
  · simp [implEDFPaperBucketRaw, coinsE, AuthL11.pImpl, AuthL11.lImpl, StateT.run_lift,
      simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp, bind_assoc]
    exact AuthL11.LeComp.sample_bind _ fun u _ => AuthL11.LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · rcases arg with ⟨P, m, r_coins⟩
    exact leComp_transmitEBucket_topGen cka prng fs Δcka qep tL par (qep + 1) htH P m r_coins hsync
      (fun _ hle => absurd (hsync.epoch_le_qep P) (by omega))
  · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply, challEBucket, StateT.run_pure, simulateQ_pure]
    exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · exact leComp_deliverE_topGen prng fs Δcka qep tL par (qep + 1) arg hsync
      (run_commitE_PRNGBucket cka prng fs Δcka qep tL par (qep + 1))
      (run_commitE_LocalBucket cka prng fs Δcka qep tL par)
      (fun r => hvRecv_forged arg.1 arg.2 (some r))
  · exact leComp_injectE_topGen prng Δcka qep tL par (qep + 1) arg hsync
      (run_commitE_PRNGBucket cka prng fs Δcka qep tL par (qep + 1))
      (run_commitE_LocalBucket cka prng fs Δcka qep tL par)
      (hvRecv_forged arg.1 arg.2 none)
  · exact leComp_corrEPaperBucket_forgedTop cka prng fs Δcka qep tL par P hsync
  · exact leComp_deliverForgeE_topGen prng Δcka qep tL par (qep + 1) df hsync
      (run_commitE_PRNGBucket cka prng fs Δcka qep tL par (qep + 1))
      (run_commitE_LocalBucket cka prng fs Δcka qep tL par)
      (hvRecv_forged df.1 df.2.2 none)

private def StepRelBucketForgedTop (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ) {α : Type}
    (x : (α × (EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I) × Option ℕ)) ×
      PRFPRNG.GameState Sig I K)
    (y : α × (EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I) × Option ℕ)) : Prop :=
  x.1.2.1.abort = true ∨ (x.1.1 = y.1 ∧ x.1.2.2 = y.2.2 ∧ SyncTopRaw prng Δcka qep tL (qep + 1) x.1.2.1 x.2 y.2.1)

private def stepPBucketForgedTop [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (q : (AuthL11.SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (stP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I) × Option ℕ)
    (sp : PRFPRNG.GameState Sig I K) :
    ProbComp (((AuthL11.SMSpecDF Γ T Sig SS RS M CCoins E).Range q ×
      (EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I) × Option ℕ)) ×
      PRFPRNG.GameState Sig I K) :=
  (simulateQ (AuthL11.pImpl prng)
    ((implEDFPaperBucketMode (hooksPRNGBucketForgedHdr cka prng fs Δcka qep tL par (qep + 1))
      (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) false isHonestHdrPRNGBucket q).run stP)).run sp

private def stepLBucketForgedTop [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (q : (AuthL11.SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (stL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I) × Option ℕ) :
    ProbComp ((AuthL11.SMSpecDF Γ T Sig SS RS M CCoins E).Range q ×
      (EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I) × Option ℕ)) :=
  simulateQ AuthL11.lImpl
    ((implEDFPaperBucketMode (hooksLocalBucketForgedHdr cka prng fs Δcka qep tL par)
      (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) false isHonestHdrLocalBucket q).run stL)

private theorem leComp_stepPBucketForgedTop_stepLBucketForgedTop
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (htH : healEpoch tL ≤ qep + 1)
    (q : (AuthL11.SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    {stP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I) × Option ℕ}
    {sp : PRFPRNG.GameState Sig I K}
    {stL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I) × Option ℕ}
    (hwinEp : stP.2 = stL.2) (hsync : SyncTopRaw prng Δcka qep tL (qep + 1) stP.1 sp stL.1) :
    AuthL11.LeComp (StepRelBucketForgedTop prng Δcka qep tL)
      (stepPBucketForgedTop cka prng fs Δcka qep tL par q stP sp)
      (stepLBucketForgedTop cka prng fs Δcka qep tL par q stL) := by
  rcases stP with ⟨esP, winEpP⟩; rcases stL with ⟨esL, winEpL⟩
  dsimp only at hwinEp hsync; subst hwinEp
  unfold stepPBucketForgedTop stepLBucketForgedTop implEDFPaperBucketMode withWinEpDFMode
  simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_mk, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure]
  refine (leComp_implEDFPaperBucketRaw_forgedTop cka prng fs Δcka qep tL par htH q hsync).bind ?_
  rintro ⟨⟨uP, esP'⟩, sp'⟩ ⟨uL, esL'⟩ (hab | ⟨hu, hsync'⟩)
  · exact AuthL11.LeComp.pure (Or.inl hab)
  · dsimp only at hu; subst hu
    refine AuthL11.LeComp.pure (Or.inr ⟨rfl, ?_, hsync'⟩)
    dsimp only
    rw [AuthL11.eraseSt_win hsync.g_eq, AuthL11.eraseSt_win hsync'.g_eq]
    revert uP
    rcases q with _ | (((((_ | _) | _) | ⟨P, c⟩) | _) | _) <;> intro uP _ <;> dsimp only
    simp only [(hsync.vp_rel P).tcur_P, (hsync.vp_rel P).tcur_L,
      isHonestHdr_eq_of_relCacheBucket hsync.cache_rel c.1]

private theorem stepPBucketForgedTop_abort
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (q : (AuthL11.SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (stP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I) × Option ℕ)
    (sp : PRFPRNG.GameState Sig I K) (hab : stP.1.abort = true) :
    ∀ r ∈ support (stepPBucketForgedTop cka prng fs Δcka qep tL par q stP sp),
      r.1.2.1.abort = true := by
  intro r hr; rcases stP with ⟨esP, winEpP⟩; dsimp only at hab
  rcases q with n | (((((q | q) | q) | q) | P) | df)
  · simp [stepPBucketForgedTop, implEDFPaperBucketMode, withWinEpDFMode, implEDFPaperBucketRaw,
      coinsE, AuthL11.pImpl, StateT.run_lift, simulateQ_bind, simulateQ_query,
      map_eq_bind_pure_comp, bind_assoc] at hr
    rcases hr with ⟨_, _, rfl⟩; exact hab
  · simp [stepPBucketForgedTop, implEDFPaperBucketMode, withWinEpDFMode, implEDFPaperBucketRaw,
      transmitEBucket, hab] at hr
    rcases hr with rfl; exact hab
  · simp [stepPBucketForgedTop, implEDFPaperBucketMode, withWinEpDFMode, implEDFPaperBucketRaw,
      challEBucket] at hr
    rcases hr with rfl; exact hab
  all_goals
    simp [stepPBucketForgedTop, implEDFPaperBucketMode, withWinEpDFMode, implEDFPaperBucketRaw,
      deliverE, injectE, corrEPaperBucket, deliverForgeE, hab] at hr
    rcases hr with rfl; exact hab

private def runPBucketForgedTop
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (oa : AuthL11.SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (stP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I) × Option ℕ)
    (sp : PRFPRNG.GameState Sig I K) : ProbComp Bool := do
  let r ← (simulateQ (AuthL11.pImpl prng)
    ((simulateQ (implEDFPaperBucketMode
      (hooksPRNGBucketForgedHdr cka prng fs Δcka qep tL par (qep + 1))
      (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) false isHonestHdrPRNGBucket) oa).run stP)).run sp
  pure (authOutBucketPaper (2 + Δcka) tL r.1.2)

private def runLBucketForgedTop
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (oa : AuthL11.SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (stL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I) × Option ℕ) :
    ProbComp Bool := do
  let r ← simulateQ AuthL11.lImpl
    ((simulateQ (implEDFPaperBucketMode
      (hooksLocalBucketForgedHdr cka prng fs Δcka qep tL par)
      (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) false isHonestHdrLocalBucket) oa).run stL)
  pure (authOutBucketPaper (2 + Δcka) tL r.2)

private theorem runPBucketForgedTop_abort
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (oa : AuthL11.SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {stP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I) × Option ℕ}
    {sp : PRFPRNG.GameState Sig I K} (hab : stP.1.abort = true) :
    𝒟[runPBucketForgedTop cka prng fs Δcka qep tL par oa stP sp] {true} = 0 := by
  induction oa using OracleComp.inductionOn generalizing stP sp with
  | pure b' =>
    rcases stP with ⟨esP, winEpP⟩; dsimp only at hab
    cases winEpP <;> simp [runPBucketForgedTop, authOutBucketPaper, authOutBucket, authOut, hab]
  | query_bind q k ih =>
    have hqb : runPBucketForgedTop cka prng fs Δcka qep tL par (liftM (OracleSpec.query q) >>= k) stP sp =
        stepPBucketForgedTop cka prng fs Δcka qep tL par q stP sp >>= fun r =>
          runPBucketForgedTop cka prng fs Δcka qep tL par (k r.1.1) r.1.2 r.2 := by
      simp [runPBucketForgedTop, stepPBucketForgedTop, simulateQ_bind, StateT.run_bind,
        map_eq_bind_pure_comp, bind_assoc]
    rw [hqb]
    exact AuthL11.evalDist_bind_eq_zero _ _ fun r hr =>
      ih r.1.1 (stepPBucketForgedTop_abort cka prng fs Δcka qep tL par q stP sp hab r hr)

private theorem runPBucketForgedTop_le_runLBucketForgedTop
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (htH : healEpoch tL ≤ qep + 1)
    (oa : AuthL11.SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {stP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I) × Option ℕ}
    {sp : PRFPRNG.GameState Sig I K}
    {stL : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I) × Option ℕ}
    (hwinEp : stP.2 = stL.2) (hsync : SyncTopRaw prng Δcka qep tL (qep + 1) stP.1 sp stL.1) :
    𝒟[runPBucketForgedTop cka prng fs Δcka qep tL par oa stP sp] {true} ≤
      𝒟[runLBucketForgedTop cka prng fs Δcka qep tL par oa stL] {true} := by
  induction oa using OracleComp.inductionOn generalizing stP sp stL with
  | pure b' =>
    rcases stP with ⟨esP, winEpP⟩; rcases stL with ⟨esL, winEpL⟩
    dsimp only at hwinEp hsync; subst hwinEp
    have hout : authOutBucketPaper (2 + Δcka) tL (esP, winEpP) =
        authOutBucketPaper (2 + Δcka) tL (esL, winEpP) := by
      cases winEpP with
      | none => rfl
      | some tWin =>
        simp only [authOutBucketPaper, authOutBucket, authOut]
        rw [hsync.abortP, hsync.abortL, AuthL11.eraseSt_win hsync.g_eq,
          AuthL11.eraseSt_authOK hsync.g_eq (2 + Δcka) tL tWin]
    simp only [runPBucketForgedTop, runLBucketForgedTop, simulateQ_pure, StateT.run_pure,
      pure_bind, hout, le_refl]
  | query_bind q k ih =>
    have hqbP : runPBucketForgedTop cka prng fs Δcka qep tL par (liftM (OracleSpec.query q) >>= k) stP sp =
        stepPBucketForgedTop cka prng fs Δcka qep tL par q stP sp >>= fun r =>
          runPBucketForgedTop cka prng fs Δcka qep tL par (k r.1.1) r.1.2 r.2 := by
      simp [runPBucketForgedTop, stepPBucketForgedTop, simulateQ_bind, StateT.run_bind,
        map_eq_bind_pure_comp, bind_assoc]
    have hqbL : runLBucketForgedTop cka prng fs Δcka qep tL par (liftM (OracleSpec.query q) >>= k) stL =
        stepLBucketForgedTop cka prng fs Δcka qep tL par q stL >>= fun r =>
          runLBucketForgedTop cka prng fs Δcka qep tL par (k r.1) r.2 := by
      simp [runLBucketForgedTop, stepLBucketForgedTop, simulateQ_bind, StateT.run_bind,
        map_eq_bind_pure_comp, bind_assoc]
    rw [hqbP, hqbL]
    refine leComp_stepPBucketForgedTop_stepLBucketForgedTop cka prng fs Δcka qep tL par htH q
      hwinEp hsync _ _ ?_
    rintro ⟨⟨uP, stP'⟩, sp'⟩ ⟨uL, stL'⟩ (hab | ⟨hu, hwinEp', hsync'⟩)
    · rw [runPBucketForgedTop_abort cka prng fs Δcka qep tL par (k uP) hab]; exact zero_le
    · dsimp only at hu; subst hu; exact ih uP hwinEp' hsync'

/-- Hop-2c top step (`t = qep + 1`, `b = true`, `ForgedHdr`): the ideal PRF-PRNG world at the final
reachable epoch `qep + 1` is bounded by `localAuthDFPaperBucketForgedHdr`. -/
theorem prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_top_le_local_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool) (htH : healEpoch tL ≤ qep + 1)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true
        (redPRNGAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par (qep + 1) A)] {true} ≤
      𝒟[localAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par A] {true} := by
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (PRFPRNG.GameState Sig I K) ProbComp) + prng.oracleImpl = AuthL11.pImpl prng := rfl
  unfold PRFPRNG.branch redPRNGAuthDFPaperBucketForgedHdr localAuthDFPaperBucketForgedHdr
    engRunDFPaperBucketMode initPRNGBucketHybrid initLocalBucket
  simp only [hpImpl, StateT.run'_eq, map_eq_bind_pure_comp,
    StateT.run_bind, simulateQ_bind, bind_assoc,
    AuthL11.simulateQ_pImpl_run_lift_sampleT, AuthL11.simulateQ_lImpl_run_lift_sampleT, pure_bind]
  refine AuthL11.evalDist_bind_mono ($ᵗ KR) _ _ fun kr _ => ?_
  refine AuthL11.evalDist_bind_mono ($ᵗ KC) _ _ fun kc _ => ?_
  have hroot0 := leComp_rootBucketGen (T := T) prng (3 + Δcka) qep tL par (qep + 1) 0 false lam none
    (prng.init kr) ({} : PRNGBucketState T Sig K I) { σ := prng.init kr, b := true }
    ({} : LocalBucketState T Sig K I) (by omega) htH (Nat.zero_lt_succ qep) rfl (fun _ _ => rfl) rfl
    (by simp) (fun _ h => by simp [resolveCorrRoot] at h)
    (fun hlt => by omega) (fun hlt => by omega) (fun _ _ => ⟨rfl, rfl⟩)
  refine hroot0 _ _ ?_
  rintro ⟨⟨res0, hP0⟩, sp0⟩ ⟨⟨σL, kL⟩, hL0⟩ hrel0
  rcases hrel0 with hnone |
    ⟨σP, σL', k', hres_eq, hL_eq, hσ_rel, hge_some, hpl_f, _, hb0, hcP0, hlcP0, hcL0, hlcL0, hft0, htab0⟩
  · dsimp only at hnone; subst hnone; simp
  · dsimp only at hres_eq hL_eq; injection hL_eq with hσL_eq hk_eq; subst hres_eq hσL_eq hk_eq
    obtain ⟨hcr0, hlt_props⟩ := hpl_f rfl
    simp only [StateT.run_pure, simulateQ_pure, StateT.run_bind, simulateQ_bind,
      pure_bind, bind_assoc, Function.comp_apply]
    exact runPBucketForgedTop_le_runLBucketForgedTop (stP := (_, none)) (stL := (_, none))
      cka prng fs Δcka qep tL par htH A rfl
      (syncTopRaw_init prng Δcka qep tL (qep + 1) (cka.initA kc) (cka.initB kc)
        (fs.initSender kL) (fs.initReceiver kL) σP σL hP0 sp0 hL0
        hσ_rel hge_some hlt_props hcr0 hb0 hcP0 hlcP0 hcL0 hlcL0 hft0 htab0)

end ForgedTopCoupling

end CryptoGames.SM.Construction.DeliverForge
