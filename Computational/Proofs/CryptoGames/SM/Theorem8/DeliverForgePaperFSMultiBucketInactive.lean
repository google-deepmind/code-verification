/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthLazy -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthFS -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthQueries

/-!
# Stage-2 Multi-Session Paper `DeliverForge` Hop-3 (`FSMultiSpec`) Bucket Zero-Query Bounds

Establishes a unified zero-query invariant (`ZeroBound`) for both `redFSAuthDFPaperMultiBucket`
and `redFSAuthDFPaperMultiBucketMode`, yielding both:
- generic bad-query exclusion (`redFSAuthDFPaperMultiBucket{,Mode}_zeroPost_gen`), and
- the inactive-slot `0`-query bound (`redFSAuthDFPaperMultiBucket_inactive_isQueryBoundP_zero`).-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme AEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.SM (GameState Pos Record Config specDF)
open _root_.CryptoGames.SM.Engine (
  Hooks EState VP Ctx HM TComp liftH abortE coinsE vSend vRecv commitE deliverE injectE)
open _root_.CryptoGames.SM.Construction (
  Header Mode PartyState sampleT mkParties healEpoch inStage2BucketGen bucketAuthCfgGen
  FSMultiSpec FSMultiBook FSMultiDFBucketState
  liftFSMultiDFBucket lookupMultiDFBucketF regSessMultiDFBucket regSessOptMultiDFBucket
  rootFSMultiDFBucketPaper hooksFSMultiDFBucketPaper hooksFSMultiDFBucketPaperMode
  isHonestHdrFSMultiDFBucket initFSMultiDFBucketPaper
  redFSAuthDFPaperMultiBucket redFSAuthDFPaperMultiBucketGen
  redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeGen)
open _root_.CryptoGames.SM.Construction.DeliverForge (
  AdversaryDF SchemeAdversaryDF MakesAtMostQueriesDF bucketAuthCfg
  engRunDFPaperBucket engRunDFPaperBucketMode
  transmitEBucket challEBucket corrEPaperBucket deliverForgeE
  implEDFPaperBucketRaw implEDFPaperBucket implEDFPaperBucketMode withWinEpDF withWinEpDFMode)
open _root_.CryptoGames.FSAEAD (
  transmitQuery challengeQuery corruptSenderQuery deliverQuery injectQuery)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)

/-- Active bucket slot invariant: `sIdx` is in range, maps back to epoch `t0`, and `t0` lies in the
`(Δbucket, tL, par)` Stage-2 bucket. -/
@[expose] def BucketSlotAt (q Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t0 sIdx : ℕ) : Prop :=
  sIdx < ((qep + 2) - healEpoch tL) * q ∧
  healEpoch tL + sIdx / q = t0 ∧
  inStage2BucketGen Δbucket tL par t0 = true

/-- Predicate-exclusion contract satisfied by any bad-query predicate `P` on `FSMultiSpec` that
forbids neither coin queries nor valid active-slot bucket queries. -/
structure BucketPredSafe {SS RS T M E : Type} (q Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (okM : M → Bool) (P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool) : Prop where
  inl_false : ∀ u, P (.inl u) = false
  corrupt_false : ∀ sIdx t0, BucketSlotAt q Δbucket qep tL par t0 sIdx →
    P (.inr ⟨sIdx, .inl (.inl (.inl (.inr ())))⟩) = false
  transmit_false : ∀ sIdx hdr m, BucketSlotAt q Δbucket qep tL par hdr.1 sIdx → okM m = true →
    P (.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inl (hdr, m)))))⟩) = false
  challenge_false : ∀ sIdx hdr m₀ m₁, BucketSlotAt q Δbucket qep tL par hdr.1 sIdx →
    okM m₀ = true → okM m₁ = true →
    P (.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inr (hdr, m₀, m₁)))))⟩) = false
  deliver_false : ∀ sIdx hdr e, BucketSlotAt q Δbucket qep tL par hdr.1 sIdx →
    P (.inr ⟨sIdx, .inl (.inr (hdr, e))⟩) = false
  inject_false : ∀ sIdx hdr e, BucketSlotAt q Δbucket qep tL par hdr.1 sIdx →
    P (.inr ⟨sIdx, .inr (hdr, e)⟩) = false

section BucketZeroEngine

private inductive ZeroBound {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (P : spec.Domain → Bool) (post : α → Prop) : OracleComp spec α → Prop where
  | pure {a : α} (ha : post a) : ZeroBound P post (Pure.pure a)
  | query_bind {t : spec.Domain} {k : spec.Range t → OracleComp spec α}
      (ht : P t = false) (hk : ∀ y, ZeroBound P post (k y)) :
      ZeroBound P post (liftM (OracleSpec.query t) >>= k)

private theorem ZeroBound.bind {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P : spec.Domain → Bool} {mid : α → Prop} {post : β → Prop}
    {mx : OracleComp spec α} {f : α → OracleComp spec β}
    (h : ZeroBound P mid mx) (hf : ∀ a, mid a → ZeroBound P post (f a)) :
    ZeroBound P post (mx >>= f) := by
  induction h with
  | pure ha => rw [pure_bind]; exact hf _ ha
  | query_bind ht _ ih => rw [bind_assoc]; exact ZeroBound.query_bind ht ih

private theorem ZeroBound.query_false {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {P : spec.Domain → Bool} {t : spec.Domain} (ht : P t = false) :
    ZeroBound P (fun _ => True) (query (spec := spec) t) := by
  have hq : (query (spec := spec) t : OracleComp spec _) = liftM (OracleSpec.query t) >>= Pure.pure := by
    rw [show (query (spec := spec) t : OracleComp spec _) = liftM (OracleSpec.query t) from rfl, bind_pure]
  rw [hq]; exact ZeroBound.query_bind ht fun _ => ZeroBound.pure trivial

private theorem ZeroBound.to_isQueryBoundP {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {P : spec.Domain → Bool} {post : α → Prop} {oa : OracleComp spec α} (h : ZeroBound P post oa) :
    oa.IsQueryBoundP (fun x => P x = true) 0 := by
  induction h with
  | pure _ => exact isQueryBoundP_pure _ _ 0
  | query_bind ht _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp [ht]), fun y => by simpa [ht] using ih y⟩

private theorem ZeroBound.of_probComp {ι₀ : Type} {spec₀ : OracleSpec.{0, 0} ι₀} {α : Type}
    {P : (unifSpec + spec₀).Domain → Bool} (hInl : ∀ u, P (.inl u) = false) (oa : ProbComp α) :
    ZeroBound P (fun _ => True) (liftM oa : OracleComp (unifSpec + spec₀) α) := by
  induction oa using OracleComp.inductionOn with
  | pure a => change ZeroBound P (fun _ => True) (Pure.pure a); exact ZeroBound.pure trivial
  | query_bind t k ih =>
    change ZeroBound P (fun _ => True)
      ((query (spec := unifSpec + spec₀) (.inl t)) >>= fun u => (liftM (k u) : OracleComp (unifSpec + spec₀) α))
    exact (ZeroBound.query_false (hInl t)).bind fun u _ => ih u

private theorem lift_sampleT_zeroBound {ι₀ : Type} {tspec : OracleSpec.{0, 0} ι₀} {HS : Type}
    {P : (unifSpec + tspec).Domain → Bool} (hInl : ∀ u, P (.inl u) = false)
    (α : Type) [SampleableType α] (h : HS) :
    ZeroBound P (fun z => z.2 = h) ((StateT.lift (sampleT (tspec := tspec) α)).run h) := by
  rw [StateT.run_lift]
  exact (ZeroBound.of_probComp hInl ($ᵗ α : ProbComp α)).bind fun _ _ => ZeroBound.pure rfl

private theorem zeroBound_simulateQ_run_of_zero_inr {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂} {S α : Type}
    (P : (unifSpec + spec₂).Domain → Bool)
    (impl : QueryImpl (unifSpec + spec₁) (StateT S (OracleComp (unifSpec + spec₂))))
    (hInl : ∀ (u : unifSpec.Domain) (st : S), ZeroBound P (fun _ => True) ((impl (.inl u)).run st))
    (oa : OracleComp (unifSpec + spec₁) α) (hq : oa.IsQueryBoundP (fun x => x.isRight = true) 0) :
    ∀ (st : S), ZeroBound P (fun _ => True) ((simulateQ impl oa).run st) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st; change ZeroBound P (fun _ => True) (Pure.pure (a, st)); exact ZeroBound.pure trivial
  | query_bind t k ih =>
    intro st; simp only [simulateQ_query_bind, StateT.run_bind]; rw [isQueryBoundP_query_bind_iff] at hq
    rcases t with u | _
    · exact (hInl u st).bind fun z _ => ih z.1 (by simpa using hq.2 z.1) z.2
    · simp at hq

private theorem zeroBound_simulateQ_run_fuel_bad {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂} {S α : Type}
    (Bad : (unifSpec + spec₁).Domain → Bool)
    (P : (unifSpec + spec₂).Domain → Bool) (Inv : ℕ → S → Prop)
    (impl : QueryImpl (unifSpec + spec₁) (StateT S (OracleComp (unifSpec + spec₂))))
    (hInl : ∀ (u : unifSpec.Domain) (rem : ℕ) (st : S),
      Inv rem st → ZeroBound P (fun z => Inv rem z.2) ((impl (.inl u)).run st))
    (hInr : ∀ (qr : spec₁.Domain) (rem : ℕ) (st : S),
      Bad (.inr qr) = false → Inv (rem + 1) st → ZeroBound P (fun z => Inv rem z.2) ((impl (.inr qr)).run st)) :
    ∀ (rem : ℕ) (oa : OracleComp (unifSpec + spec₁) α),
      oa.IsQueryBoundP (fun x => x.isRight = true) rem →
      oa.IsQueryBoundP (fun x => Bad x = true) 0 →
      ∀ (st : S), Inv rem st → ZeroBound P (fun _ => True) ((simulateQ impl oa).run st) := by
  intro rem oa
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => intro _ _ st _; change ZeroBound P (fun _ => True) (Pure.pure (a, st)); exact ZeroBound.pure trivial
  | query_bind t k ih =>
    intro hq hbad st hst; simp only [simulateQ_query_bind, StateT.run_bind]
    rw [isQueryBoundP_query_bind_iff] at hq hbad
    have hnb : ¬ (Bad t = true) := hbad.1.resolve_right (Nat.lt_irrefl 0)
    have hbad_cont : ∀ u, (k u).IsQueryBoundP (fun x => Bad x = true) 0 :=
      fun u => by simpa [hnb] using hbad.2 u
    rcases t with u | qr
    · exact (hInl u rem st hst).bind fun z hz => ih z.1 rem (by simpa using hq.2 z.1) (hbad_cont z.1) z.2 hz
    · rcases rem with _ | rem'
      · simp at hq
      · exact (hInr qr rem' st (Bool.eq_false_iff.mpr hnb) hst).bind fun z hz =>
          ih z.1 rem' (by simpa using hq.2 z.1) (hbad_cont z.1) z.2 hz

private theorem lift_inr_query_eq {ι₁ ι₂ : Type}
    {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂} (q₀ : s₂.Domain) :
    (liftM (OracleSpec.query q₀) : OracleComp (s₁ + s₂) (s₂.Range q₀)) =
      liftM (OracleSpec.query (spec := s₁ + s₂) (Sum.inr q₀)) := rfl

private theorem liftH_zeroBound {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γv T Sv SSv RSv M E α : Type}
    {P : (unifSpec + tspec).Domain → Bool} {Post : α × HS → Prop}
    {x : HM tspec HS α} {es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS}
    (hx : ZeroBound P Post (x.run es.h)) :
    ZeroBound P (fun z => Post (z.1, z.2.h) ∧ z.2.g = es.g ∧ z.2.abort = es.abort)
      ((liftH x).run es) := by
  unfold liftH; exact hx.bind fun ⟨_, _⟩ hpost => ZeroBound.pure ⟨hpost, rfl, rfl⟩

private theorem liftFSMultiDFBucket_query_zeroBound {SS RS T M E Sig K I : Type}
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool} (sIdx : ℕ)
    (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    (hq : P (.inr ⟨sIdx, q₀⟩) = false) (h : FSMultiDFBucketState T Sig K I E) :
    ZeroBound P (fun z => z.2 = h)
      ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
        sIdx (liftM (OracleSpec.query q₀))).run h) := by
  have hstep :
      ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
        sIdx (liftM (OracleSpec.query q₀))).run h) =
        (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>=
          fun r => Pure.pure (r, h)) := by
    rw [lift_inr_query_eq]; simp [liftFSMultiDFBucket, StateT.run_lift]
  rw [hstep]; exact (ZeroBound.query_false hq).bind fun _ _ => ZeroBound.pure rfl

private theorem healEpoch_le_of_inStage2BucketGen {Δbucket t0 : ℕ} {tL : Option ℕ} {par : Bool}
    (hΔb : 2 ≤ Δbucket) (hb : inStage2BucketGen Δbucket tL par t0 = true) : healEpoch tL ≤ t0 := by
  rcases tL with _ | l
  · exact Nat.zero_le _
  · unfold inStage2BucketGen at hb; rw [Bool.and_eq_true] at hb
    simp only [_root_.CryptoGames.SM.lastLeakGuessAdmissible, _root_.CryptoGames.SM.healedBy,
      healEpoch, decide_eq_true_eq] at hb ⊢; omega

private theorem bucketSlotAt_of_bucket {q Δbucket qep t0 r : ℕ} {tL : Option ℕ} {par : Bool}
    (hqpos : 0 < q) (hΔb : 2 ≤ Δbucket) (ht_hi : t0 ≤ qep + 1)
    (hbuck : inStage2BucketGen Δbucket tL par t0 = true) (hr : r < q) :
    BucketSlotAt q Δbucket qep tL par t0 (q * (t0 - healEpoch tL) + r) := by
  have ht_lo : healEpoch tL ≤ t0 := healEpoch_le_of_inStage2BucketGen hΔb hbuck
  set d := t0 - healEpoch tL
  have ht0_eq : healEpoch tL + d = t0 := by omega
  have hd_succ : d + 1 ≤ (qep + 2) - healEpoch tL := by omega
  have hlt : q * d + r < ((qep + 2) - healEpoch tL) * q := calc
    q * d + r < q * d + q := Nat.add_lt_add_left hr (q * d)
    _ = (d + 1) * q := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d q]
    _ ≤ ((qep + 2) - healEpoch tL) * q := Nat.mul_le_mul_right q hd_succ
  have hdiv : (q * d + r) / q = d := by
    rw [Nat.add_comm (q * d) r, Nat.add_mul_div_left r d hqpos, Nat.div_eq_of_lt hr, Nat.zero_add]
  exact ⟨hlt, by rw [hdiv, ht0_eq], hbuck⟩

private def BucketVPInv {Γ T RSt SS RS : Type} (q Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) : Prop :=
  (∀ sIdx, vp.vS = some (.inr sIdx) →
    (∃ t0, BucketSlotAt q Δbucket qep tL par t0 sIdx) ∧
    (vp.id.sendsIn (vp.tcur + 1) = false → BucketSlotAt q Δbucket qep tL par vp.tcur sIdx)) ∧
  (∀ t' sIdx, vp.vR t' = some (.inr sIdx) → BucketSlotAt q Δbucket qep tL par t' sIdx)

private def BucketHInv {T RSt K I E : Type} (q Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (rem : ℕ)
    (h : FSMultiDFBucketState T RSt K I E) : Prop :=
  (∀ t, 1 ≤ t → (h.sessions t).length + rem ≤ q) ∧
  (∀ t c sIdx, h.cache t = some c → c.2.2.2 = some sIdx → BucketSlotAt q Δbucket qep tL par t sIdx)

private theorem BucketHInv.mono {T RSt K I E : Type} {q Δbucket qep rem₁ rem₂ : ℕ}
    {tL : Option ℕ} {par : Bool} {h : FSMultiDFBucketState T RSt K I E}
    (hle : rem₁ ≤ rem₂) (hH : BucketHInv q Δbucket qep tL par rem₂ h) :
    BucketHInv q Δbucket qep tL par rem₁ h :=
  ⟨fun t ht => by have := hH.1 t ht; omega, hH.2⟩

private def BucketESInv {Γ T RSt SS RS M E K I : Type} (q Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (rem : ℕ)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiDFBucketState T RSt K I E)) : Prop :=
  (∀ P, BucketVPInv q Δbucket qep tL par (es.g.st P)) ∧ BucketHInv q Δbucket qep tL par rem es.h

private theorem BucketESInv.mono {Γ T RSt SS RS M E K I : Type} {q Δbucket qep rem₁ rem₂ : ℕ}
    {tL : Option ℕ} {par : Bool}
    {es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiDFBucketState T RSt K I E)}
    (hle : rem₁ ≤ rem₂) (hes : BucketESInv q Δbucket qep tL par rem₂ es) :
    BucketESInv q Δbucket qep tL par rem₁ es :=
  ⟨hes.1, hes.2.mono hle⟩

private theorem sendsIn_succ_of_false (p : Party) (t' : ℕ) (hf : p.sendsIn t' = false) :
    p.sendsIn (t' + 1) = true := by
  cases p <;> simp [Party.sendsIn] at hf ⊢ <;> omega

private theorem epMgmt_st_eq {St M C : Type} {g s₁ : GameState St M C} {Δ qep : ℕ} {P : Party}
    {bad : Bool} (h : g.epMgmt Δ qep P bad = some s₁) : s₁.st = g.st := by
  unfold GameState.epMgmt at h
  split at h <;> split at h
  · cases h
  · simp only [Option.some.injEq] at h; subst h; dsimp only; split <;> rfl
  · cases h
  · simp only [Option.some.injEq] at h; subst h; rfl

private theorem bucketVPInv_update {Γ T RSt SS RS : Type} {q Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool}
    {st : Party → VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)} (hst : ∀ Q, BucketVPInv q Δbucket qep tL par (st Q))
    (P : Party) {vp' : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)} (hvp' : BucketVPInv q Δbucket qep tL par vp')
    (Q : Party) : BucketVPInv q Δbucket qep tL par (Function.update st P vp' Q) := by
  by_cases hQP : Q = P
  · subst hQP; simpa only [Function.update_self] using hvp'
  · simpa only [Function.update_of_ne hQP] using hst Q

private theorem lookupMultiDFBucketF_zeroBound {SS RS T M E RSt K I : Type}
    [DecidableEq I] [SampleableType K]
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool} (hInl : ∀ u, P (.inl u) = false)
    (t0 : ℕ) (ik : I) (h : FSMultiDFBucketState T RSt K I E) :
    ZeroBound P (fun z => z.2.sessions = h.sessions ∧ z.2.cache = h.cache)
      ((lookupMultiDFBucketF (SS := SS) (RS := RS) (M := M) t0 ik).run h) := by
  unfold lookupMultiDFBucketF; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (h.fTable t0).lookup ik with
  | some _ => simp only [StateT.run_pure]; exact ZeroBound.pure ⟨rfl, rfl⟩
  | none =>
    simp only [StateT.run_bind]
    refine (lift_sampleT_zeroBound hInl K h).bind fun ⟨_, h1⟩ hh1 => ?_
    dsimp only at hh1; simp only [StateT.run_modify, StateT.run_pure, pure_bind]
    exact ZeroBound.pure ⟨by rw [hh1], by rw [hh1]⟩

private theorem regSessMultiDFBucket_step {T RSt K I E : Type} [DecidableEq I]
    {q Δbucket qep t0 rem : ℕ} {tL : Option ℕ} {par : Bool}
    (hqpos : 0 < q) (hΔb : 2 ≤ Δbucket) (ht1 : 1 ≤ t0) (ht_hi : t0 ≤ qep + 1)
    (hbuck : inStage2BucketGen Δbucket tL par t0 = true) (ik : I)
    (h : FSMultiDFBucketState T RSt K I E) (hH : BucketHInv q Δbucket qep tL par (rem + 1) h) :
    BucketSlotAt q Δbucket qep tL par t0 (regSessMultiDFBucket (q + 1) tL t0 ik h).1 ∧
      BucketHInv q Δbucket qep tL par rem (regSessMultiDFBucket (q + 1) tL t0 ik h).2 := by
  have hlen : (h.sessions t0).length < q := by have := hH.1 t0 ht1; omega
  unfold regSessMultiDFBucket; simp only [Nat.add_sub_cancel]; split_ifs with hmem
  · exact ⟨bucketSlotAt_of_bucket hqpos hΔb ht_hi hbuck
      (Nat.lt_trans (List.idxOf_lt_length_of_mem hmem) hlen), hH.mono (Nat.le_succ rem)⟩
  · refine ⟨bucketSlotAt_of_bucket hqpos hΔb ht_hi hbuck hlen, ⟨fun t ht => ?_, hH.2⟩⟩
    by_cases hEq : t = t0
    · subst hEq; have := hH.1 t ht1; simp only [Function.update_self, List.length_append, List.length_singleton]; omega
    · have := hH.1 t ht; simp only [Function.update_of_ne hEq]; omega

private theorem regSessOptMultiDFBucket_step {T RSt K I E : Type} [DecidableEq I]
    {q Δbucket qep t0 rem : ℕ} {tL : Option ℕ} {par : Bool}
    (hqpos : 0 < q) (hΔb : 2 ≤ Δbucket) (ht1 : 1 ≤ t0) (sid : Option I)
    (hsid : ∀ ik, sid = some ik → t0 ≤ qep + 1 ∧ inStage2BucketGen Δbucket tL par t0 = true)
    (h : FSMultiDFBucketState T RSt K I E) (hH : BucketHInv q Δbucket qep tL par (rem + 1) h) :
    (∀ sIdx, (regSessOptMultiDFBucket (q + 1) tL t0 sid h).1 = some sIdx →
        BucketSlotAt q Δbucket qep tL par t0 sIdx) ∧
      BucketHInv q Δbucket qep tL par rem (regSessOptMultiDFBucket (q + 1) tL t0 sid h).2 := by
  cases sid with
  | none => exact ⟨fun _ hs => by simp [regSessOptMultiDFBucket] at hs, hH.mono (Nat.le_succ rem)⟩
  | some ik =>
    obtain ⟨ht_hi, hbuck⟩ := hsid ik rfl
    obtain ⟨hSlot, hH'⟩ := regSessMultiDFBucket_step hqpos hΔb ht1 ht_hi hbuck ik h hH
    exact ⟨fun sIdx hs => by simp only [regSessOptMultiDFBucket, Option.some.injEq] at hs; exact hs ▸ hSlot,
      by simpa [regSessOptMultiDFBucket] using hH'⟩

private theorem rootFSMultiDFBucketPaper_zeroBound {KR RSt K I T SS RS M E : Type}
    [DecidableEq I] [SampleableType I] [SampleableType K]
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool} (hInl : ∀ u, P (.inl u) = false)
    (prng : PRFPRNG KR RSt I K) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : RSt) (h : FSMultiDFBucketState T RSt K I E) :
    ZeroBound P
      (fun z => z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧
        (∀ ik, z.1.2.2 = some ik → t0 ≤ qep + 1 ∧ inStage2BucketGen Δbucket tL par t0 = true))
      ((rootFSMultiDFBucketPaper (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
        prng Δbucket qep tL par t0 pl ik0 σ0).run h) := by
  unfold rootFSMultiDFBucketPaper; dsimp only; split
  · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨rfl, rfl, fun _ hs => by cases hs⟩
  · next h1 =>
    have ht_hi : t0 ≤ qep + 1 := by
      by_cases hlt : qep + 1 < t0
      · simp [hlt] at h1
      · omega
    split
    · next hbuck =>
      split
      · simp only [StateT.run_bind]
        refine (lift_sampleT_zeroBound hInl I h).bind fun ⟨_, h1'⟩ hh1 => ?_
        refine (lift_sampleT_zeroBound hInl K h1').bind fun ⟨_, h2'⟩ hh2 => ?_
        dsimp only at hh1 hh2; simp only [StateT.run_pure]
        exact ZeroBound.pure ⟨by rw [hh2, hh1], by rw [hh2, hh1], fun _ _ => ⟨ht_hi, hbuck⟩⟩
      · simp only [StateT.run_bind]
        refine (lookupMultiDFBucketF_zeroBound hInl t0 ik0 h).bind fun ⟨_, _⟩ ⟨hs1, hc1⟩ => ?_
        simp only [StateT.run_pure]; exact ZeroBound.pure ⟨hs1, hc1, fun _ _ => ⟨ht_hi, hbuck⟩⟩
    · split
      · simp only [StateT.run_bind]
        refine (lift_sampleT_zeroBound hInl I h).bind fun ⟨_, h1'⟩ hh1 => ?_
        refine (lift_sampleT_zeroBound hInl K h1').bind fun ⟨_, h2'⟩ hh2 => ?_
        dsimp only at hh1 hh2; simp only [StateT.run_pure]
        exact ZeroBound.pure ⟨by rw [hh2, hh1], by rw [hh2, hh1], fun _ hs => by cases hs⟩
      · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨rfl, rfl, fun _ hs => by cases hs⟩

private theorem initFSMultiDFBucketPaper_zero_any {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool} (hInl : ∀ u, P (.inl u) = false)
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) :
    ZeroBound P (fun _ => True)
      ((initFSMultiDFBucketPaper L cka prng fs lam Δbucket qep tL par).run
        ({} : FSMultiDFBucketState T RSt K I E)) := by
  unfold initFSMultiDFBucketPaper; simp only [StateT.run_bind]
  refine (lift_sampleT_zeroBound hInl KR ({} : FSMultiDFBucketState T RSt K I E)).bind fun ⟨kr, h1⟩ _ => ?_
  refine (lift_sampleT_zeroBound hInl KC h1).bind fun ⟨_, h2⟩ _ => ?_
  refine (rootFSMultiDFBucketPaper_zeroBound (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
    hInl prng Δbucket qep tL par 0 false lam (prng.init kr) h2).bind fun _ _ => ?_
  simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]; exact ZeroBound.pure trivial

private theorem initFSMultiDFBucketPaper_zeroBound {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool} (hInl : ∀ u, P (.inl u) = false)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    {q Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool} (hqpos : 0 < q) (hΔb : 2 ≤ Δbucket) :
    ZeroBound P
      (fun z => BucketHInv q Δbucket qep tL par q z.2 ∧
        ∀ vAB, z.1 = some vAB →
          BucketVPInv q Δbucket qep tL par vAB.1 ∧ BucketVPInv q Δbucket qep tL par vAB.2)
      ((initFSMultiDFBucketPaper (q + 1) cka prng fs lam Δbucket qep tL par).run
        ({} : FSMultiDFBucketState T RSt K I E)) := by
  unfold initFSMultiDFBucketPaper; simp only [StateT.run_bind]
  let h0 : FSMultiDFBucketState T RSt K I E := {}
  refine (lift_sampleT_zeroBound hInl KR h0).bind fun ⟨kr, h1⟩ hh1 => ?_
  refine (lift_sampleT_zeroBound hInl KC h1).bind fun ⟨kc, h2⟩ hh2 => ?_
  refine (rootFSMultiDFBucketPaper_zeroBound (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
    hInl prng Δbucket qep tL par 0 false lam (prng.init kr) h2).bind
    fun ⟨⟨σ, kVal, sid⟩, h3⟩ ⟨hs3, hc3, hsid⟩ => ?_
  dsimp only at hh1 hh2; simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
  have hsess3 : h3.sessions = fun _ => [] := by rw [hs3, hh2, hh1]
  have hcache3 : h3.cache = fun _ => none := by rw [hc3, hh2, hh1]
  have hReg :
      (∀ sIdx, (regSessOptMultiDFBucket (q + 1) tL 0 sid h3).1 = some sIdx →
        BucketSlotAt q Δbucket qep tL par 0 sIdx) ∧
        BucketHInv q Δbucket qep tL par q (regSessOptMultiDFBucket (q + 1) tL 0 sid h3).2 := by
    cases sid with
    | none =>
      exact ⟨fun _ hs => by simp [regSessOptMultiDFBucket] at hs,
        ⟨fun _ _ => by simp [regSessOptMultiDFBucket, hsess3],
         fun _ _ _ hc => by simp [regSessOptMultiDFBucket, hcache3] at hc⟩⟩
    | some ik =>
      obtain ⟨ht_hi, hbuck⟩ := hsid ik rfl
      have h0s : h3.sessions 0 = [] := congrFun hsess3 0
      have hSlot0 := bucketSlotAt_of_bucket hqpos hΔb ht_hi hbuck hqpos
      dsimp only [regSessOptMultiDFBucket, regSessMultiDFBucket]
      simp only [h0s, List.not_mem_nil, ↓reduceIte, List.length_nil, Nat.add_sub_cancel,
        List.nil_append, Option.some.injEq]
      exact ⟨fun _ hs => hs ▸ hSlot0,
        ⟨fun t ht => by simp [Function.update_of_ne (by omega : t ≠ 0), hsess3],
         fun _ _ _ hc => by simp [hcache3] at hc⟩⟩
  refine ZeroBound.pure ⟨hReg.2, fun vAB hvAB => ?_⟩
  simp only [Option.some.injEq] at hvAB; subst hvAB
  cases hopt : (regSessOptMultiDFBucket (q + 1) tL 0 sid h3).1 with
  | none =>
    exact ⟨⟨fun _ hs => by simp [mkParties] at hs, fun _ _ hr => by simp [mkParties] at hr⟩,
      ⟨fun _ hs => by simp [mkParties] at hs, fun _ _ hr => by simp [mkParties] at hr⟩⟩
  | some sIdx =>
    have hSlot0 := hReg.1 sIdx hopt
    refine ⟨⟨fun _ hs => by simp [mkParties] at hs, fun t' idx' hr => ?_⟩,
      ⟨fun idx' hs => ?_, fun _ _ hr => by simp [mkParties] at hr⟩⟩
    · simp only [mkParties] at hr; split_ifs at hr with ht'; subst ht'
      simp only [Option.some.injEq, Sum.inr.injEq] at hr; exact hr ▸ hSlot0
    · simp only [mkParties, Option.some.injEq, Sum.inr.injEq] at hs; subst hs
      exact ⟨⟨0, hSlot0⟩, fun _ => hSlot0⟩

private def pairOk {M : Type} (okM : M → Bool) (m : M) : Option (M × M) → Prop
  | none => okM m = true
  | some (m₀, m₁) => okM m₀ = true ∧ okM m₁ = true

private theorem startSend_zeroBound {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool} (hInl : ∀ u, P (.inl u) = false)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) {q Δcka Δbucket qep t0 rem : ℕ}
    {tL : Option ℕ} {par la : Bool} (hqpos : 0 < q) (hΔb : 2 ≤ Δbucket) (ht1 : 1 ≤ t0)
    (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (Pt : Party) (γ0 : Γ) (σ0 : RSt) (r0 : Option CCoins)
    (h : FSMultiDFBucketState T RSt K I E) (hH : BucketHInv q Δbucket qep tL par (rem + 1) h) :
    ZeroBound P
      (fun z => BucketHInv q Δbucket qep tL par rem z.2 ∧
        ∀ out, z.1 = some out → ∀ sIdx, out.2.2.2 = .inr sIdx → BucketSlotAt q Δbucket qep tL par t0 sIdx)
      (((hooksFSMultiDFBucketPaper (q + 1) cka prng fs Δcka Δbucket qep tL par la).startSend
        ctx Pt t0 γ0 σ0 r0).run h) := by
  dsimp only [hooksFSMultiDFBucketPaper]
  have hStep : ∀ (coins : CCoins) (h1 : FSMultiDFBucketState T RSt K I E),
      BucketHInv q Δbucket qep tL par (rem + 1) h1 →
      ZeroBound P
        (fun (z : Option (Γ × T × RSt × (SS ⊕ ℕ)) × FSMultiDFBucketState T RSt K I E) =>
          BucketHInv q Δbucket qep tL par rem z.2 ∧
            ∀ out, z.1 = some out → ∀ sIdx, out.2.2.2 = Sum.inr sIdx →
              BucketSlotAt q Δbucket qep tL par t0 sIdx)
        ((do
          let cOut := cka.send γ0 coins
          let (σ', kVal, sid) ← rootFSMultiDFBucketPaper (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
            prng Δbucket qep tL par t0 (_root_.CryptoGames.SM.Construction.postLeakDFBucket tL ctx) cOut.2.2 σ0
          let s1 ← get
          let (optIdx, s2) := regSessOptMultiDFBucket (q + 1) tL t0 sid s1
          set { s2 with cache := Function.update s2.cache t0 (some (cOut.2.1, σ', kVal, optIdx)) }
          let ssv : SS ⊕ ℕ := match optIdx with
            | none => .inl (fs.initSender kVal)
            | some sIdx => .inr sIdx
          return some (cOut.1, cOut.2.1, σ', ssv)).run h1) := by
    intro coins h1 hH1; simp only [StateT.run_bind]
    refine (rootFSMultiDFBucketPaper_zeroBound (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
      hInl prng Δbucket qep tL par t0 _ (cka.send γ0 coins).2.2 σ0 h1).bind
      fun ⟨⟨σ', kVal, sid⟩, h2⟩ ⟨hs2, hc2, hsid⟩ => ?_
    simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
    obtain ⟨hOpt, hH3⟩ := regSessOptMultiDFBucket_step hqpos hΔb ht1 sid hsid h2 ⟨hs2 ▸ hH1.1, hc2 ▸ hH1.2⟩
    refine ZeroBound.pure ⟨⟨hH3.1, fun t c sIdx hc hEq => ?_⟩, fun out hout sIdx hssv => ?_⟩
    · by_cases ht : t = t0
      · subst ht; simp only [Function.update_self, Option.some.injEq] at hc; subst hc; exact hOpt sIdx hEq
      · simp only [Function.update_of_ne ht] at hc; exact hH3.2 t c sIdx hc hEq
    · simp only [Option.some.injEq] at hout; subst hout
      cases hopt : (regSessOptMultiDFBucket (q + 1) tL t0 sid h2).1 with
      | none => simp [hopt] at hssv
      | some idx' => simp only [hopt, Sum.inr.injEq] at hssv; exact hssv ▸ hOpt idx' hopt
  rcases r0 with _ | c
  · simp only [StateT.run_bind]
    exact (lift_sampleT_zeroBound hInl CCoins h).bind fun ⟨coins, h1⟩ hh1 =>
      hStep coins h1 (by dsimp only at hh1; exact hh1 ▸ hH)
  · simp only [StateT.run_bind, StateT.run_pure, pure_bind]; exact hStep c h hH

private theorem startRecv_zeroBound {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool} (hInl : ∀ u, P (.inl u) = false)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) {q Δcka Δbucket qep t0 rem : ℕ}
    {tL : Option ℕ} {par la : Bool} (hqpos : 0 < q) (hΔb : 2 ≤ Δbucket) (ht1 : 1 ≤ t0)
    (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (Pt : Party) (γ0 : Γ) (σ0 : RSt) (tn0 : T)
    (h : FSMultiDFBucketState T RSt K I E) (hH : BucketHInv q Δbucket qep tL par (rem + 1) h) :
    ZeroBound P
      (fun z => BucketHInv q Δbucket qep tL par rem z.2 ∧
        ∀ out, z.1 = some (some out) → ∀ sIdx, out.2.2 = .inr sIdx → BucketSlotAt q Δbucket qep tL par t0 sIdx)
      (((hooksFSMultiDFBucketPaper (q + 1) cka prng fs Δcka Δbucket qep tL par la).startRecv
        ctx Pt t0 γ0 σ0 tn0).run h) := by
  dsimp only [hooksFSMultiDFBucketPaper]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  have hNoneBranch : ZeroBound P
      (fun (z : Option (Option (Γ × RSt × (RS ⊕ ℕ))) × FSMultiDFBucketState T RSt K I E) =>
        BucketHInv q Δbucket qep tL par rem z.2 ∧
          ∀ out, z.1 = some (some out) → ∀ sIdx, out.2.2 = Sum.inr sIdx →
            BucketSlotAt q Δbucket qep tL par t0 sIdx)
      ((if !(qep + 1 < t0) && inStage2BucketGen Δbucket tL par t0 then
          if tL.isSome && (t0 == healEpoch tL) then
            return (none : Option (Option (Γ × RSt × (RS ⊕ ℕ))))
          else if _root_.CryptoGames.SM.Construction.postLeakDFBucket tL ctx then
            let kk := cka.receive γ0 tn0
            let p := prng.up σ0 kk.2
            return some (some (kk.1, p.1, (Sum.inl (fs.initReceiver p.2) : RS ⊕ ℕ)))
          else do
            let kk := cka.receive γ0 tn0
            let _ ← lookupMultiDFBucketF (SS := SS) (RS := RS) (M := M) t0 kk.2
            let s1 ← get
            let (sIdx, s2) := regSessMultiDFBucket (q + 1) tL t0 kk.2 s1
            set s2
            return some (some (kk.1, (prng.up σ0 kk.2).1, (Sum.inr sIdx : RS ⊕ ℕ)))
        else return some none : HM (FSMultiSpec SS RS T M E) (FSMultiDFBucketState T RSt K I E)
          (Option (Option (Γ × RSt × (RS ⊕ ℕ))))).run h) := by
    split
    · next hcond =>
      rw [Bool.and_eq_true] at hcond
      have ht_hi : t0 ≤ qep + 1 := by
        by_cases hlt : qep + 1 < t0
        · simp [hlt] at hcond
        · omega
      split
      · simp only [StateT.run_pure]
        exact ZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun _ hout => by cases hout⟩
      · split
        · simp only [StateT.run_pure]
          exact ZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun out hout _ hrsv => by
            simp only [Option.some.injEq] at hout; subst hout; simp at hrsv⟩
        · simp only [StateT.run_bind]
          refine (lookupMultiDFBucketF_zeroBound hInl t0 (cka.receive γ0 tn0).2 h).bind
            fun ⟨_, h1⟩ ⟨hs1, hc1⟩ => ?_
          simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
          obtain ⟨hSlot, hH2⟩ := regSessMultiDFBucket_step hqpos hΔb ht1 ht_hi hcond.2
            (cka.receive γ0 tn0).2 h1 ⟨hs1 ▸ hH.1, hc1 ▸ hH.2⟩
          exact ZeroBound.pure ⟨hH2, fun out hout sIdx hrsv => by
            simp only [Option.some.injEq] at hout; subst hout; simp only [Sum.inr.injEq] at hrsv; exact hrsv ▸ hSlot⟩
    · simp only [StateT.run_pure]
      exact ZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun _ hout => by cases hout⟩
  rcases hc : h.cache t0 with _ | ⟨tCached, σc, kVal, optIdx⟩
  · simpa only [hc] using hNoneBranch
  · by_cases ht : tCached = tn0
    · subst ht; simp only [↓reduceIte, StateT.run_pure]
      refine ZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun out hout sIdx hrsv => ?_⟩
      simp only [Option.some.injEq] at hout; subst hout; rcases optIdx with _ | idx'
      · simp at hrsv
      · simp only [Sum.inr.injEq] at hrsv; exact hrsv ▸ hH.2 t0 (tCached, σc, kVal, some idx') idx' hc rfl
    · simpa only [hc, ht, ↓reduceIte] using hNoneBranch

private theorem fsSend_zeroBound {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q Δcka Δbucket qep : ℕ} {tL : Option ℕ} {par la : Bool} {okM : M → Bool}
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    (hSafe : BucketPredSafe q Δbucket qep tL par okM P)
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (Pt : Party) (t' : ℕ) (ssv : SS ⊕ ℕ) (hdr : Header T) (m : M) (pair : Option (M × M))
    (h : FSMultiDFBucketState T RSt K I E)
    (hssv : ∀ sIdx, ssv = .inr sIdx → BucketSlotAt q Δbucket qep tL par hdr.1 sIdx)
    (hm : pairOk okM m pair) :
    ZeroBound P
      (fun z => z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧
        ∀ v' e, z.1 = some (v', e) → ∀ sIdx, v' = .inr sIdx → ssv = .inr sIdx)
      (((hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la).fsSend
        ctx Pt t' ssv hdr m pair).run h) := by
  dsimp only [hooksFSMultiDFBucketPaper]; cases ssv with
  | inl ss =>
    simp only [StateT.run_pure]; exact ZeroBound.pure ⟨rfl, rfl, fun _ _ hs _ hv => by
      simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩; simp at hv⟩
  | inr sIdx =>
    have hSlot := hssv sIdx rfl
    have hTail : ∀ h' : FSMultiDFBucketState T RSt K I E, h'.sessions = h.sessions → h'.cache = h.cache →
        ZeroBound P (fun z => z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧
          ∀ v' e, z.1 = some (v', e) → ∀ sIdx', v' = .inr sIdx' → (.inr sIdx : SS ⊕ ℕ) = .inr sIdx')
          ((do
            let e? ← match pair with
              | some (m₀, m₁) => liftFSMultiDFBucket sIdx (challengeQuery (SenderState := SS) (ReceiverState := RS) hdr m₀ m₁)
              | none => liftFSMultiDFBucket sIdx (transmitQuery (SenderState := SS) (ReceiverState := RS) hdr m)
            match e? with
            | none => return (none : Option ((SS ⊕ ℕ) × E))
            | some e =>
              modify fun st : FSMultiDFBucketState T RSt K I E =>
                let b := (st.book sIdx).getD {}
                let cnt' := b.fsCount + 1
                let b' : FSMultiBook T E := { b with fsCount := cnt', fsTrans := (cnt', hdr, e) :: b.fsTrans }
                { st with book := Function.update st.book sIdx (some b') }
              return some (.inr sIdx, e)).run h') := by
      intro h' hse' hca'
      rcases pair with _ | ⟨m₀, m₁⟩ <;> simp only [StateT.run_bind] <;>
        (refine (liftFSMultiDFBucket_query_zeroBound sIdx _
            (by first | exact hSafe.transmit_false sIdx hdr m hSlot hm
                      | exact hSafe.challenge_false sIdx hdr m₀ m₁ hSlot hm.1 hm.2) h').bind
            fun ⟨e?, h2⟩ hh2 => ?_;
         dsimp only at hh2; subst hh2; rcases e? with _ | e
         · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨hse', hca', fun _ _ hs => by cases hs⟩
         · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
           exact ZeroBound.pure ⟨hse', hca', fun _ _ hs _ hv => by
             simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩; exact hv⟩)
    simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · simp only [StateT.run_bind]
      refine (liftFSMultiDFBucket_query_zeroBound sIdx _ (hSafe.corrupt_false sIdx hdr.1 hSlot) h).bind
        fun ⟨o, h1⟩ hh1 => ?_
      dsimp only at hh1; rcases o with _ | _
      · simp only [StateT.run_pure, Bool.not_false, ↓reduceIte]
        exact ZeroBound.pure ⟨by rw [hh1], by rw [hh1], fun _ _ hs => by cases hs⟩
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hTail _ (by rw [hh1]) (by rw [hh1])
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hTail h rfl rfl

private theorem fsRecv_zeroBound {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q Δcka Δbucket qep : ℕ} {tL : Option ℕ} {par la : Bool} {okM : M → Bool}
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    (hSafe : BucketPredSafe q Δbucket qep tL par okM P)
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (Pt : Party) (t' : ℕ) (rsv : RS ⊕ ℕ) (hdr : Header T) (e : E)
    (rec : Option (Record M (Header T × E))) (h : FSMultiDFBucketState T RSt K I E)
    (hrsv : ∀ sIdx, rsv = .inr sIdx → BucketSlotAt q Δbucket qep tL par hdr.1 sIdx) :
    ZeroBound P
      (fun z => z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧
        ∀ v' i m, z.1 = some (some (v', i, m)) → ∀ sIdx, v' = .inr sIdx → rsv = .inr sIdx)
      (((hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la).fsRecv
        ctx Pt t' rsv hdr e rec).run h) := by
  dsimp only [hooksFSMultiDFBucketPaper]; cases rsv with
  | inl rs =>
    simp only [StateT.run_pure]; exact ZeroBound.pure ⟨rfl, rfl, fun _ _ _ hs _ hv => by
      cases hfr : fs.receive rs hdr e with
      | none => simp [hfr] at hs
      | some _ => simp only [hfr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _, _⟩; simp at hv⟩
  | inr sIdx =>
    have hSlot := hrsv sIdx rfl
    let matched : Option (ℕ × Header T × E) := ((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))
    have hTail : ∀ h' : FSMultiDFBucketState T RSt K I E, h'.sessions = h.sessions → h'.cache = h.cache →
        ZeroBound P (fun (z : Option (Option ((RS ⊕ ℕ) × ℕ × M)) × FSMultiDFBucketState T RSt K I E) =>
          z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧
          ∀ v' i m, z.1 = some (some (v', i, m)) → ∀ sIdx', v' = .inr sIdx' → (.inr sIdx : RS ⊕ ℕ) = .inr sIdx')
          ((do
            let res ← if matched.isSome then liftFSMultiDFBucket sIdx (deliverQuery (SenderState := SS) (ReceiverState := RS) hdr e)
              else liftFSMultiDFBucket sIdx (injectQuery (SenderState := SS) (ReceiverState := RS) hdr e)
            match res with
            | none => return (none : Option (Option ((RS ⊕ ℕ) × ℕ × M)))
            | some .rejected => return some none
            | some (.accepted i mo') =>
              let s1 ← get
              let bk1 := (s1.book sIdx).getD {}
              if la && matched.isNone && (!bk1.sCorr) && bk1.fsCount < i then
                modify fun st : FSMultiDFBucketState T RSt K I E => { st with lfWin := true }
                return none
              else
                let drop := (matched.map (fun (x : ℕ × Header T × E) => x.1)).getD i
                modify fun st : FSMultiDFBucketState T RSt K I E =>
                  let b := (st.book sIdx).getD {}
                  let b' : FSMultiBook T E := { b with fsTrans := b.fsTrans.filter (·.1 != drop) }
                  { st with book := Function.update st.book sIdx (some b') }
                match mo', rec with
                | some m, _ => return some (some ((.inr sIdx : RS ⊕ ℕ), i, m))
                | none, some r => return some (some ((.inr sIdx : RS ⊕ ℕ), i, r.msg))
                | none, none => return none : HM (FSMultiSpec SS RS T M E) (FSMultiDFBucketState T RSt K I E) _).run h') := by
      intro h' hse' hca'
      split_ifs <;> simp only [StateT.run_bind] <;>
        (refine (liftFSMultiDFBucket_query_zeroBound sIdx _
            (by first | exact hSafe.deliver_false sIdx hdr e hSlot
                      | exact hSafe.inject_false sIdx hdr e hSlot) h').bind
            fun ⟨res, h2⟩ hh2 => ?_;
         dsimp only at hh2; subst hh2; rcases res with _ | (_ | ⟨i, mo'⟩)
         · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨hse', hca', fun _ _ _ hs => by cases hs⟩
         · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨hse', hca', fun _ _ _ hs => by cases hs⟩
         · simp only [StateT.run_bind, StateT.run_get, pure_bind]; split_ifs
           · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
             exact ZeroBound.pure ⟨hse', hca', fun _ _ _ hs => by cases hs⟩
           · simp only [StateT.run_bind, StateT.run_modify, pure_bind]; rcases mo' with _ | m
             · rcases rec with _ | rec0
               · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨hse', hca', fun _ _ _ hs => by cases hs⟩
               · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨hse', hca', fun _ _ _ hs _ hv => by
                   simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _, _⟩; exact hv⟩
             · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨hse', hca', fun _ _ _ hs _ hv => by
                 simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _, _⟩; exact hv⟩)
    simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · simp only [StateT.run_bind]
      refine (liftFSMultiDFBucket_query_zeroBound sIdx _ (hSafe.corrupt_false sIdx hdr.1 hSlot) h).bind
        fun ⟨o, h1⟩ hh1 => ?_
      dsimp only at hh1; rcases o with _ | _
      · simp only [StateT.run_pure, Bool.not_false, ↓reduceIte]
        exact ZeroBound.pure ⟨by rw [hh1], by rw [hh1], fun _ _ _ hs => by cases hs⟩
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hTail _ (by rw [hh1]) (by rw [hh1])
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hTail h rfl rfl

private theorem reveal_zeroBound {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q Δcka Δbucket qep : ℕ} {tL : Option ℕ} {par la : Bool} {okM : M → Bool}
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    (hSafe : BucketPredSafe q Δbucket qep tL par okM P)
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (Pt : Party) (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) (h : FSMultiDFBucketState T RSt K I E)
    (hvp : BucketVPInv q Δbucket qep tL par vp) :
    ZeroBound P (fun z => z.2.sessions = h.sessions ∧ z.2.cache = h.cache)
      (((hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la).reveal ctx Pt vp).run h) := by
  dsimp only [hooksFSMultiDFBucketPaper]; rcases hvs_eq : vp.vS with _ | (ss | sIdx)
  · split_ifs <;> exact ZeroBound.pure ⟨rfl, rfl⟩
  · split_ifs <;> exact ZeroBound.pure ⟨rfl, rfl⟩
  · obtain ⟨t0, hSlot⟩ := (hvp.1 sIdx hvs_eq).1
    simp only [StateT.run_bind]
    refine (liftFSMultiDFBucket_query_zeroBound sIdx _ (hSafe.corrupt_false sIdx t0 hSlot) h).bind
      fun ⟨o, h1⟩ hh1 => ?_
    dsimp only at hh1; rcases o with _ | _
    · simp only [StateT.run_pure, pure_bind]; exact ZeroBound.pure ⟨by rw [hh1], by rw [hh1]⟩
    · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
      split_ifs <;> simp only [StateT.run_pure] <;> exact ZeroBound.pure ⟨by rw [hh1], by rw [hh1]⟩

private structure BucketZeroHooks {Γ T RSt SS RS M E CCoins K I : Type}
    (q Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (okM : M → Bool)
    (P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool)
    (hk : Hooks (FSMultiSpec SS RS T M E) (FSMultiDFBucketState T RSt K I E)
      Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) : Prop where
  startSend_zb : ∀ {t0 rem : ℕ}, 1 ≤ t0 → ∀ ctx Pt γ0 σ0 r0 h, BucketHInv q Δbucket qep tL par (rem + 1) h →
    ZeroBound P (fun z => BucketHInv q Δbucket qep tL par rem z.2 ∧
      ∀ out, z.1 = some out → ∀ sIdx, out.2.2.2 = .inr sIdx → BucketSlotAt q Δbucket qep tL par t0 sIdx)
      ((hk.startSend ctx Pt t0 γ0 σ0 r0).run h)
  startRecv_zb : ∀ {t0 rem : ℕ}, 1 ≤ t0 → ∀ ctx Pt γ0 σ0 tn0 h, BucketHInv q Δbucket qep tL par (rem + 1) h →
    ZeroBound P (fun z => BucketHInv q Δbucket qep tL par rem z.2 ∧
      ∀ out, z.1 = some (some out) → ∀ sIdx, out.2.2 = .inr sIdx → BucketSlotAt q Δbucket qep tL par t0 sIdx)
      ((hk.startRecv ctx Pt t0 γ0 σ0 tn0).run h)
  fsSend_zb : ∀ ctx Pt t' ssv hdr m pair h,
    (∀ sIdx, ssv = .inr sIdx → BucketSlotAt q Δbucket qep tL par hdr.1 sIdx) → pairOk okM m pair →
    ZeroBound P (fun z => z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧
      ∀ v' e, z.1 = some (v', e) → ∀ sIdx, v' = .inr sIdx → ssv = .inr sIdx)
      ((hk.fsSend ctx Pt t' ssv hdr m pair).run h)
  fsRecv_zb : ∀ ctx Pt t' rsv hdr e rec h,
    (∀ sIdx, rsv = .inr sIdx → BucketSlotAt q Δbucket qep tL par hdr.1 sIdx) →
    ZeroBound P (fun z => z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧
      ∀ v' i m, z.1 = some (some (v', i, m)) → ∀ sIdx, v' = .inr sIdx → rsv = .inr sIdx)
      ((hk.fsRecv ctx Pt t' rsv hdr e rec).run h)
  reveal_zb : ∀ ctx Pt vp h, BucketVPInv q Δbucket qep tL par vp →
    ZeroBound P (fun z => z.2.sessions = h.sessions ∧ z.2.cache = h.cache) ((hk.reveal ctx Pt vp).run h)
  commit_zb : ∀ ctx Pt old new h,
    ZeroBound P (fun z => z.1 = some new ∧ z.2 = h) ((hk.commit ctx Pt old new).run h)

private theorem paper_zeroHooks {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q Δcka Δbucket qep : ℕ} {tL : Option ℕ} {par la : Bool} {okM : M → Bool}
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    (hSafe : BucketPredSafe q Δbucket qep tL par okM P) (hqpos : 0 < q) (hΔb : 2 ≤ Δbucket)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) :
    BucketZeroHooks q Δbucket qep tL par okM P
      (hooksFSMultiDFBucketPaper (q + 1) cka prng fs Δcka Δbucket qep tL par la) where
  startSend_zb ht1 ctx Pt γ0 σ0 r0 h hH :=
    startSend_zeroBound (Δcka := Δcka) (la := la) hSafe.inl_false cka prng fs hqpos hΔb ht1 ctx Pt γ0 σ0 r0 h hH
  startRecv_zb ht1 ctx Pt γ0 σ0 tn0 h hH :=
    startRecv_zeroBound hSafe.inl_false cka prng fs hqpos hΔb ht1 ctx Pt γ0 σ0 tn0 h hH
  fsSend_zb := fsSend_zeroBound hSafe (q + 1) cka prng fs
  fsRecv_zb := fsRecv_zeroBound hSafe (q + 1) cka prng fs
  reveal_zb := reveal_zeroBound hSafe (q + 1) cka prng fs
  commit_zb _ _ _ _ _ := by dsimp only [hooksFSMultiDFBucketPaper]; simp only [StateT.run_pure]; exact ZeroBound.pure ⟨rfl, rfl⟩

private theorem paperMode_zeroHooks {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q Δcka Δbucket qep : ℕ} {gMain : Bool} {tL : Option ℕ} {par la : Bool} {okM : M → Bool}
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    (hSafe : BucketPredSafe q Δbucket qep tL par okM P) (hqpos : 0 < q) (hΔb : 2 ≤ Δbucket)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) :
    BucketZeroHooks q Δbucket qep tL par okM P
      (hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs Δcka Δbucket qep gMain tL par la) where
  startSend_zb ht1 ctx Pt γ0 σ0 r0 h hH :=
    startSend_zeroBound (Δcka := Δcka) (la := la) hSafe.inl_false cka prng fs hqpos hΔb ht1 ctx Pt γ0 σ0 r0 h hH
  startRecv_zb ht1 ctx Pt γ0 σ0 tn0 h hH := by
    dsimp only [hooksFSMultiDFBucketPaperMode]; cases gMain
    · exact startRecv_zeroBound hSafe.inl_false cka prng fs hqpos hΔb ht1 ctx Pt γ0 σ0 tn0 h hH
    · simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
      rcases hc : h.cache _ with _ | ⟨tCached, σc, kVal, optIdx⟩
      · dsimp only; split_ifs <;> simp only [StateT.run_pure] <;>
          exact ZeroBound.pure ⟨hH.mono (Nat.le_succ _), fun _ hout => by cases hout⟩
      · dsimp only; by_cases ht : tCached = tn0
        · subst ht; simp only [↓reduceIte, StateT.run_pure]
          refine ZeroBound.pure ⟨hH.mono (Nat.le_succ _), fun out hout sIdx hrsv => ?_⟩
          simp only [Option.some.injEq] at hout; subst hout; rcases optIdx with _ | idx'
          · simp at hrsv
          · simp only [Sum.inr.injEq] at hrsv; exact hrsv ▸ hH.2 _ (tCached, σc, kVal, some idx') idx' hc rfl
        · simp only [ht, ↓reduceIte]; split_ifs <;> simp only [StateT.run_pure] <;>
            exact ZeroBound.pure ⟨hH.mono (Nat.le_succ _), fun _ hout => by cases hout⟩
  fsSend_zb := fsSend_zeroBound (la := la) hSafe (q + 1) cka prng fs
  fsRecv_zb := fsRecv_zeroBound (la := la) hSafe (q + 1) cka prng fs
  reveal_zb ctx Pt vp h hvp := by
    dsimp only [hooksFSMultiDFBucketPaperMode]; cases gMain
    · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
      · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨rfl, rfl⟩
      · exact reveal_zeroBound (la := la) hSafe (q + 1) cka prng fs ctx Pt vp h hvp
    · exact reveal_zeroBound (la := la) hSafe (q + 1) cka prng fs ctx Pt vp h hvp
  commit_zb _ _ _ _ _ := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper]
    simp only [StateT.run_pure]; exact ZeroBound.pure ⟨rfl, rfl⟩

private theorem vSend_zeroBound {Γ CCoins T RSt K I SS RS M E : Type} [Inhabited E]
    {q Δbucket qep rem : ℕ} {tL : Option ℕ} {par : Bool} {okM : M → Bool}
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    {hk : Hooks (FSMultiSpec SS RS T M E) (FSMultiDFBucketState T RSt K I E)
      Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ)}
    (hzh : BucketZeroHooks q Δbucket qep tL par okM P hk)
    (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (Pt : Party) (s : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ))
    (m : M) (pair : Option (M × M)) (r : Option CCoins) (h : FSMultiDFBucketState T RSt K I E)
    (hs : BucketVPInv q Δbucket qep tL par s) (hH : BucketHInv q Δbucket qep tL par (rem + 1) h)
    (hm : pairOk okM m pair) :
    ZeroBound P (fun z => BucketHInv q Δbucket qep tL par rem z.2 ∧
      ∀ sc, z.1 = some sc → BucketVPInv q Δbucket qep tL par sc.1)
      ((vSend hk ctx Pt s m pair r).run h) := by
  unfold vSend; dsimp only; split_ifs with hnsend0
  · simp only [StateT.run_bind, pure_bind]
    refine (hzh.startSend_zb (Nat.succ_pos _) ctx Pt s.γ s.root r h hH).bind fun ⟨o, h1⟩ ⟨hH1, hss⟩ => ?_
    rcases o with _ | ⟨γ', T', σ', ss⟩
    · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨hH1, fun _ hc => by cases hc⟩
    · simp only [StateT.run_bind]
      refine (hzh.fsSend_zb ctx Pt (s.tcur + 1) ss (s.tcur + 1, some T') m pair h1
        (fun sIdx hv_eq => hss (γ', T', σ', ss) rfl sIdx hv_eq) hm).bind
        fun ⟨res, h2⟩ ⟨hse2, hca2, hv_eq⟩ => ?_
      have hH2 : BucketHInv q Δbucket qep tL par rem h2 := ⟨hse2 ▸ hH1.1, hca2 ▸ hH1.2⟩
      rcases res with _ | ⟨v', e⟩
      · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨hH2, fun _ hc => by cases hc⟩
      · simp only [StateT.run_pure]; refine ZeroBound.pure ⟨hH2, fun sc hc => ?_⟩
        simp only [Option.some.injEq] at hc; subst hc; refine ⟨fun sIdx hv' => ?_, hs.2⟩
        simp only [Option.some.injEq] at hv'
        have hSlot := hss (γ', T', σ', ss) rfl sIdx (hv_eq v' e rfl sIdx hv')
        exact ⟨⟨s.tcur + 1, hSlot⟩, fun _ => hSlot⟩
  · simp only [pure_bind]
    have hnsend : s.id.sendsIn (s.tcur + 1) = false := Bool.eq_false_iff.mpr hnsend0
    have hH0 := hH.mono (Nat.le_succ rem)
    rcases hv : s.vS with _ | v
    · exact ZeroBound.pure ⟨hH0, fun sc hc => by simp only [Option.some.injEq] at hc; subst hc; exact hs⟩
    · simp only [StateT.run_bind]
      refine (hzh.fsSend_zb ctx Pt s.tcur v (s.tcur, s.curCkaMsg) m pair h
        (fun sIdx hv_eq => (hs.1 sIdx (hv ▸ hv_eq ▸ rfl)).2 hnsend) hm).bind
        fun ⟨res, h2⟩ ⟨hse2, hca2, hv_eq⟩ => ?_
      have hH2 : BucketHInv q Δbucket qep tL par rem h2 := ⟨hse2 ▸ hH0.1, hca2 ▸ hH0.2⟩
      rcases res with _ | ⟨v', e⟩
      · exact ZeroBound.pure ⟨hH2, fun _ hc => by cases hc⟩
      · refine ZeroBound.pure ⟨hH2, fun sc hc => ?_⟩
        simp only [Option.some.injEq] at hc; subst hc; refine ⟨fun sIdx hv' => ?_, hs.2⟩
        simp only [Option.some.injEq] at hv'; exact hs.1 sIdx (hv ▸ (hv_eq v' e rfl sIdx hv') ▸ rfl)

private theorem vRecv_zeroBound {Γ CCoins T RSt K I SS RS M E : Type} [DecidableEq T]
    {q Δbucket qep rem : ℕ} {tL : Option ℕ} {par : Bool} {okM : M → Bool}
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    {hk : Hooks (FSMultiSpec SS RS T M E) (FSMultiDFBucketState T RSt K I E)
      Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ)}
    (hzh : BucketZeroHooks q Δbucket qep tL par okM P hk)
    (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (Pt : Party) (s : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ))
    (c : Header T × E) (rec : Option (Record M (Header T × E))) (h : FSMultiDFBucketState T RSt K I E)
    (hs : BucketVPInv q Δbucket qep tL par s) (hH : BucketHInv q Δbucket qep tL par (rem + 1) h) :
    ZeroBound P (fun z => BucketHInv q Δbucket qep tL par rem z.2 ∧
      ∀ stim, z.1 = some (some stim) → BucketVPInv q Δbucket qep tL par stim.1)
      ((vRecv hk ctx Pt s c rec).run h) := by
  unfold vRecv; dsimp only; split
  · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun _ hc => by cases hc⟩
  · next hguard =>
    have hsends_false : s.id.sendsIn c.1.1 = false := by
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1
    split
    · next hEqEp =>
      have ht1 : 1 ≤ c.1.1 := by omega
      cases c.1.2 with
      | none =>
        simp only [StateT.run_pure, pure_bind]
        exact ZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun _ hc => by cases hc⟩
      | some Tn =>
        simp only [StateT.run_bind, pure_bind]
        refine (hzh.startRecv_zb ht1 ctx Pt s.γ s.root Tn h hH).bind fun ⟨o, h1⟩ ⟨hH1, hrs⟩ => ?_
        rcases o with _ | (_ | ⟨γ', σ', rs⟩)
        · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨hH1, fun _ hc => by cases hc⟩
        · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨hH1, fun _ hc => by cases hc⟩
        · simp only [Function.update_self]
          refine (hzh.fsRecv_zb ctx Pt c.1.1 rs c.1 c.2 rec h1 (hrs (γ', σ', rs) rfl)).bind
            fun ⟨res, h2⟩ ⟨hse2, hca2, hv_eq⟩ => ?_
          have hH2 : BucketHInv q Δbucket qep tL par rem h2 := ⟨hse2 ▸ hH1.1, hca2 ▸ hH1.2⟩
          rcases res with _ | (_ | ⟨v', i, m⟩)
          · exact ZeroBound.pure ⟨hH2, fun _ hc => by cases hc⟩
          · exact ZeroBound.pure ⟨hH2, fun _ hc => by cases hc⟩
          · refine ZeroBound.pure ⟨hH2, fun stim hc => ?_⟩
            simp only [Option.some.injEq] at hc; subst hc
            refine ⟨fun sIdx hv => ⟨(hs.1 sIdx hv).1, fun hns => by
              rw [sendsIn_succ_of_false s.id c.1.1 hsends_false] at hns; exact Bool.noConfusion hns⟩,
              fun t'' sIdx hr => ?_⟩
            by_cases ht'' : t'' = c.1.1
            · subst ht''; simp only [Function.update_self, Option.some.injEq] at hr
              exact hrs (γ', σ', rs) rfl sIdx (hv_eq v' i m rfl sIdx hr)
            · simp only [Function.update_of_ne ht''] at hr; exact hs.2 t'' sIdx hr
    · simp only [pure_bind]; have hH0 := hH.mono (Nat.le_succ rem)
      rcases hv : s.vR c.1.1 with _ | v
      · exact ZeroBound.pure ⟨hH0, fun _ hc => by cases hc⟩
      · simp only [StateT.run_bind]
        refine (hzh.fsRecv_zb ctx Pt c.1.1 v c.1 c.2 rec h
          (fun sIdx hv_eq => hs.2 c.1.1 sIdx (hv ▸ hv_eq ▸ rfl))).bind
          fun ⟨res, h2⟩ ⟨hse2, hca2, hv_eq⟩ => ?_
        have hH2 : BucketHInv q Δbucket qep tL par rem h2 := ⟨hse2 ▸ hH0.1, hca2 ▸ hH0.2⟩
        rcases res with _ | (_ | ⟨v', i, m⟩)
        · exact ZeroBound.pure ⟨hH2, fun _ hc => by cases hc⟩
        · exact ZeroBound.pure ⟨hH2, fun _ hc => by cases hc⟩
        · refine ZeroBound.pure ⟨hH2, fun stim hc => ?_⟩
          simp only [Option.some.injEq] at hc; subst hc; refine ⟨hs.1, fun t'' sIdx hr => ?_⟩
          by_cases ht'' : t'' = c.1.1
          · subst ht''; simp only [Function.update_self, Option.some.injEq] at hr
            exact hs.2 c.1.1 sIdx (hv ▸ (hv_eq v' i m rfl sIdx hr) ▸ rfl)
          · simp only [Function.update_of_ne ht''] at hr; exact hs.2 t'' sIdx hr

private theorem commitE_zeroBound {Γ CCoins T RSt K I SS RS M E : Type} [DecidableEq T] [DecidableEq M]
    {q Δbucket qep rem : ℕ} {tL : Option ℕ} {par : Bool} {okM : M → Bool}
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    {hk : Hooks (FSMultiSpec SS RS T M E) (FSMultiDFBucketState T RSt K I E)
      Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ)}
    (hzh : BucketZeroHooks q Δbucket qep tL par okM P hk)
    (s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (Pt : Party)
    (old new : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) (pos : Pos)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiDFBucketState T RSt K I E))
    (hs : ∀ Q, BucketVPInv q Δbucket qep tL par (s.st Q)) (hnew : BucketVPInv q Δbucket qep tL par new)
    (hes : BucketESInv q Δbucket qep tL par rem es) :
    ZeroBound P (fun z => BucketESInv q Δbucket qep tL par rem z.2 ∧
      ∀ s1, z.1 = some s1 → ∀ Q, BucketVPInv q Δbucket qep tL par (s1.st Q))
      ((commitE hk s Pt old new pos).run es) := by
  unfold commitE; rw [StateT.run_bind]
  refine (liftH_zeroBound (hzh.commit_zb (s.accept Pt new pos) Pt old new es.h)).bind
    fun ⟨o, es1⟩ ⟨⟨ho, hh1⟩, hg1, _⟩ => ?_
  dsimp only at ho hh1; subst ho; simp only [StateT.run_pure]
  refine ZeroBound.pure ⟨⟨fun Q => hg1 ▸ hes.1 Q, hh1 ▸ hes.2⟩, fun s1 hs1 Q => ?_⟩
  simp only [Option.some.injEq] at hs1; subst hs1
  exact bucketVPInv_update (bucketVPInv_update hs Pt hnew) Pt hnew Q

private theorem coinsE_zeroBound {ι₀ : Type} {tspec : OracleSpec.{0, 0} ι₀}
    {Γv T Sv SSv RSv M E HS : Type}
    {P : (unifSpec + tspec).Domain → Bool} {Q : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS → Prop}
    (hInl : ∀ u, P (.inl u) = false) (u : unifSpec.Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (hes : Q es) :
    ZeroBound P (fun z => Q z.2) ((coinsE u).run es) := by
  unfold coinsE; rw [StateT.run_lift]
  exact (ZeroBound.query_false (hInl u)).bind fun _ _ => ZeroBound.pure hes

private theorem withWinEpDF_zeroBound {ι₀ : Type} {tspec : OracleSpec.{0, 0} ι₀}
    {St Msg Coins C S' : Type} {P : (unifSpec + tspec).Domain → Bool} {Q : S' → Prop}
    (ctEpoch : C → ℕ) (hasWin : S' → Bool)
    (impl : QueryImpl (unifSpec + specDF St Msg Coins C) (StateT S' (TComp tspec)))
    (t : (unifSpec + specDF St Msg Coins C).Domain) (st : S' × Option ℕ)
    (h : ZeroBound P (fun z => Q z.2) ((impl t).run st.1)) :
    ZeroBound P (fun z => Q z.2.1) ((withWinEpDF ctEpoch hasWin impl t).run st) := by
  unfold withWinEpDF; dsimp only [StateT.run_mk]; exact h.bind fun ⟨_, _⟩ hs' => ZeroBound.pure hs'

private theorem withWinEpDFMode_zeroBound {ι₀ : Type} {tspec : OracleSpec.{0, 0} ι₀}
    {St Msg Coins T' E' VPt HS : Type} {P : (unifSpec + tspec).Domain → Bool}
    {Q : EState VPt Msg (Header T' × E') HS → Prop}
    (gMain : Bool) (isHonest : HS → Header T' → Bool) (epOf : VPt → ℕ)
    (impl : QueryImpl (unifSpec + specDF St Msg Coins (Header T' × E'))
      (StateT (EState VPt Msg (Header T' × E') HS) (TComp tspec)))
    (t : (unifSpec + specDF St Msg Coins (Header T' × E')).Domain)
    (st : EState VPt Msg (Header T' × E') HS × Option ℕ)
    (h : ZeroBound P (fun z => Q z.2) ((impl t).run st.1)) :
    ZeroBound P (fun z => Q z.2.1) ((withWinEpDFMode gMain isHonest epOf impl t).run st) := by
  unfold withWinEpDFMode; split
  · exact withWinEpDF_zeroBound _ _ impl t st h
  · dsimp only [StateT.run_mk]; exact h.bind fun ⟨_, _⟩ hs' => ZeroBound.pure hs'

private theorem implEDFPaperBucketRaw_inr_zeroBound {Γ CCoins T RSt K I SS RS M E : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {q Δbucket qep rem : ℕ} {tL : Option ℕ} {par : Bool} {okM : M → Bool}
    {Bad : (unifSpec + specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain → Bool}
    (hBadSend : ∀ Pt m r, Bad (.inr (.inl (.inl (.inl (.inl (.inl (Pt, m, r))))))) = false → okM m = true)
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    {hk : Hooks (FSMultiSpec SS RS T M E) (FSMultiDFBucketState T RSt K I E)
      Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ)}
    (hzh : BucketZeroHooks q Δbucket qep tL par okM P hk)
    (Δ maxSkip : ℕ) (cfg : Config M)
    (qr : (specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiDFBucketState T RSt K I E))
    (hnb : Bad (.inr qr) = false) (hes : BucketESInv q Δbucket qep tL par (rem + 1) es) :
    ZeroBound P (fun z => BucketESInv q Δbucket qep tL par rem z.2)
      ((implEDFPaperBucketRaw hk Δ qep maxSkip cfg (.inr qr)).run es) := by
  rcases qr with ((((q1 | q2) | q3) | q4) | q5) | q6
  · rcases q1 with ⟨Pt, m, r⟩
    have hm : okM m = true := hBadSend Pt m r hnb
    change ZeroBound _ _ ((transmitEBucket _ Δ qep (Pt, m, r)).run es)
    unfold transmitEBucket; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · simp only [StateT.run_pure]; exact ZeroBound.pure (hes.mono (Nat.le_succ rem))
    · cases hep : es.g.epMgmt Δ qep Pt r.isSome with
      | none => simp only [StateT.run_pure]; exact ZeroBound.pure (hes.mono (Nat.le_succ rem))
      | some s1 =>
        have hst1 := epMgmt_st_eq hep; dsimp only; rw [StateT.run_bind]
        refine (liftH_zeroBound (vSend_zeroBound hzh s1 Pt (s1.st Pt) m none r es.h
          (hst1 ▸ hes.1 Pt) hes.2 hm)).bind fun ⟨o, es1⟩ ⟨⟨hH1, ho⟩, hg1, _⟩ => ?_
        cases o with
        | none =>
          simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
        | some p =>
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact ZeroBound.pure ⟨bucketVPInv_update (fun Q => hst1 ▸ hes.1 Q) Pt (ho p rfl), hH1⟩
  · change ZeroBound _ _ ((challEBucket q2).run es); unfold challEBucket
    simp only [StateT.run_pure]; exact ZeroBound.pure (hes.mono (Nat.le_succ rem))
  · rcases q3 with ⟨Pt, c⟩
    change ZeroBound _ _ ((deliverE _ maxSkip cfg (Pt, c)).run es)
    unfold deliverE; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · simp only [StateT.run_pure]; exact ZeroBound.pure (hes.mono (Nat.le_succ rem))
    · cases es.g.inTransit Pt.other c with
      | none => simp only [StateT.run_pure]; exact ZeroBound.pure (hes.mono (Nat.le_succ rem))
      | some r =>
        dsimp only; rw [StateT.run_bind]
        refine (liftH_zeroBound (vRecv_zeroBound hzh es.g Pt (es.g.st Pt) c (some r) es.h
          (hes.1 Pt) hes.2)).bind fun ⟨o, es1⟩ ⟨⟨hH1, ho⟩, hg1, _⟩ => ?_
        rcases o with _ | (_ | ⟨st', t', i', m'⟩)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
        · dsimp only; split <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;>
            exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
        · dsimp only; rw [StateT.run_bind]
          refine (commitE_zeroBound hzh es.g Pt (es.g.st Pt) st' r.pos es1 hes.1
            (ho (st', t', i', m') rfl) ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩).bind fun ⟨s1?, es2⟩ ⟨hes2, hs1?⟩ => ?_
          cases s1? with
          | none => simp only [StateT.run_pure]; exact ZeroBound.pure hes2
          | some s1 =>
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            refine ZeroBound.pure ⟨fun Q => ?_, hes2.2⟩; dsimp only; split <;> exact hs1? s1 rfl Q
  · rcases q4 with ⟨Pt, c⟩
    change ZeroBound _ _ ((injectE _ Δ qep cfg (Pt, c)).run es)
    unfold injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · simp only [StateT.run_pure]; exact ZeroBound.pure (hes.mono (Nat.le_succ rem))
    · rw [StateT.run_bind]
      refine (liftH_zeroBound (vRecv_zeroBound hzh es.g Pt (es.g.st Pt) c none es.h (hes.1 Pt) hes.2)).bind
        fun ⟨o, es1⟩ ⟨⟨hH1, ho⟩, hg1, _⟩ => ?_
      rcases o with _ | (_ | ⟨st', t', i', m'⟩)
      · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
        exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
      · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
      · dsimp only; split_ifs
        · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
        · rw [StateT.run_bind]
          refine (commitE_zeroBound hzh es.g Pt (es.g.st Pt) st' ⟨Pt.other, t', i'⟩ es1 hes.1
            (ho _ rfl) ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩).bind fun ⟨s1?, es2⟩ ⟨hes2, hs1?⟩ => ?_
          cases s1? with
          | none => simp only [StateT.run_pure]; exact ZeroBound.pure hes2
          | some s1 =>
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            exact ZeroBound.pure ⟨hs1? s1 rfl, hes2.2⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
        · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
  · change ZeroBound _ _ ((corrEPaperBucket _ q5).run es)
    unfold corrEPaperBucket; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · simp only [StateT.run_pure]; exact ZeroBound.pure (hes.mono (Nat.le_succ rem))
    · rw [StateT.run_bind]
      refine (liftH_zeroBound (hzh.reveal_zb es.g q5 (es.g.st q5) es.h (hes.1 q5))).bind
        fun ⟨o, es1⟩ ⟨⟨hse1, hca1⟩, hg1, _⟩ => ?_
      have hH1 : BucketHInv q Δbucket qep tL par rem es1.h := ⟨hse1 ▸ (hes.2.mono (Nat.le_succ rem)).1, hca1 ▸ hes.2.2⟩
      cases o with
      | none =>
        simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
        exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
      | some _ =>
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
        exact ZeroBound.pure ⟨hes.1, hH1⟩
  · rcases q6 with ⟨Pt, c, c'⟩
    change ZeroBound _ _ ((deliverForgeE _ Δ qep cfg (Pt, c, c')).run es)
    unfold deliverForgeE; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · simp only [StateT.run_pure]; exact ZeroBound.pure (hes.mono (Nat.le_succ rem))
    · cases es.g.inTransit Pt.other c with
      | none => simp only [StateT.run_pure]; exact ZeroBound.pure (hes.mono (Nat.le_succ rem))
      | some r =>
        dsimp only; split
        · simp only [StateT.run_pure]; exact ZeroBound.pure (hes.mono (Nat.le_succ rem))
        · rw [StateT.run_bind]
          refine (liftH_zeroBound (vRecv_zeroBound hzh es.g Pt (es.g.st Pt) c' none es.h (hes.1 Pt) hes.2)).bind
            fun ⟨o, es1⟩ ⟨⟨hH1, ho⟩, hg1, _⟩ => ?_
          rcases o with _ | (_ | ⟨st', t', i', m'⟩)
          · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
          · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
          · dsimp only; split_ifs
            · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
            · rw [StateT.run_bind]
              refine (commitE_zeroBound hzh es.g Pt (es.g.st Pt) st' ⟨Pt.other, t', i'⟩ es1 hes.1
                (ho _ rfl) ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩).bind fun ⟨s1?, es2⟩ ⟨hes2, hs1?⟩ => ?_
              cases s1? with
              | none => simp only [StateT.run_pure]; exact ZeroBound.pure hes2
              | some s1 =>
                simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
                exact ZeroBound.pure ⟨hs1? s1 rfl, hes2.2⟩
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
              exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩
            · simp only [StateT.run_pure]; exact ZeroBound.pure ⟨fun Q => hg1 ▸ hes.1 Q, hH1⟩

private theorem bucketCore_zeroBound_gen
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    {q Δcka Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool} {okM : M → Bool}
    {Bad : (unifSpec + specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain → Bool}
    (hBadSend : ∀ Pt m r, Bad (.inr (.inl (.inl (.inl (.inl (.inl (Pt, m, r))))))) = false → okM m = true)
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    (hSafe : BucketPredSafe q Δbucket qep tL par okM P) (hΔb : 2 ≤ Δbucket)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (hk : Hooks (FSMultiSpec SS RS T M E) (FSMultiDFBucketState T RSt K I E)
      Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ))
    (hzh : 0 < q → BucketZeroHooks q Δbucket qep tL par okM P hk)
    (impl : QueryImpl (unifSpec + specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (StateT (EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
        (FSMultiDFBucketState T RSt K I E) × Option ℕ) (TComp (FSMultiSpec SS RS T M E))))
    (hWrap : ∀ {Q : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
        (FSMultiDFBucketState T RSt K I E) → Prop} (t : _) (st : _),
      ZeroBound P (fun z => Q z.2)
        ((implEDFPaperBucketRaw hk (2 + Δcka) qep fs.maxSkip (bucketAuthCfgGen Δbucket tL par) t).run st.1) →
      ZeroBound P (fun z => Q z.2.1) ((impl t).run st))
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q)
    (hbad : A.IsQueryBoundP (fun x => Bad x = true) 0)
    (outFn : Option (Bool × (EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
      (FSMultiDFBucketState T RSt K I E) × Option ℕ)) → Bool)
    (m : TComp (FSMultiSpec SS RS T M E) Bool)
    (hm : m = (initFSMultiDFBucketPaper (q + 1) cka prng fs lam Δbucket qep tL par).run {} >>=
      fun ⟨vs, h⟩ => match vs with
      | none => pure (outFn none)
      | some (vA, vB) =>
        let g : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E :=
          { st := fun Pt => match Pt with | .A => vA | .B => vB, b := false }
        (simulateQ impl A).run ({ g, h }, none) >>= fun res => pure (outFn (some res))) :
    m.IsQueryBoundP (fun x => P x = true) 0 := by
  rw [hm]
  apply ZeroBound.to_isQueryBoundP (post := fun _ => True)
  have hq' : A.IsQueryBoundP (fun x => x.isRight = true) q := hq.of_imp fun x hx => by cases x <;> exact hx
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · refine (initFSMultiDFBucketPaper_zero_any hSafe.inl_false 1 cka prng fs lam Δbucket qep tL par).bind
      fun ⟨vs, h⟩ _ => ?_
    rcases vs with _ | ⟨vA, vB⟩
    · exact ZeroBound.pure trivial
    · refine (zeroBound_simulateQ_run_of_zero_inr P impl
        (fun u st => hWrap (Q := fun _ => True) (.inl u) st
          (coinsE_zeroBound (Q := fun _ => True) hSafe.inl_false u st.1 trivial))
        A hq' _).bind fun _ _ => ZeroBound.pure trivial
  · refine (initFSMultiDFBucketPaper_zeroBound hSafe.inl_false cka prng fs lam hqpos hΔb).bind
      fun ⟨vs, h⟩ ⟨hH, hvs⟩ => ?_
    rcases vs with _ | ⟨vA, vB⟩
    · exact ZeroBound.pure trivial
    · obtain ⟨hvA, hvB⟩ := hvs (vA, vB) rfl
      let es₀ : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiDFBucketState T RSt K I E) :=
        { g := { st := fun Pt => match Pt with | .A => vA | .B => vB, b := false }, h := h }
      have hes₀ : BucketESInv q Δbucket qep tL par q es₀ :=
        ⟨fun Pt => by cases Pt with | A => exact hvA | B => exact hvB, hH⟩
      refine (zeroBound_simulateQ_run_fuel_bad Bad P (fun rem st => BucketESInv q Δbucket qep tL par rem st.1) impl
        (fun u rem st hst => hWrap (.inl u) st (coinsE_zeroBound hSafe.inl_false u st.1 hst))
        (fun qr rem st hnb hst => hWrap (.inr qr) st
          (implEDFPaperBucketRaw_inr_zeroBound hBadSend (hzh hqpos)
            (2 + Δcka) fs.maxSkip (bucketAuthCfgGen Δbucket tL par) qr st.1 hnb hst))
        q A hq' hbad (es₀, none) hes₀).bind fun _ _ => ZeroBound.pure trivial

end BucketZeroEngine

/-- Generic zero-query bound on `redFSAuthDFPaperMultiBucket` for any predicate `P` satisfying
`BucketPredSafe`. -/
theorem redFSAuthDFPaperMultiBucket_zeroPost_gen
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    {q Δcka Δbucket qep : ℕ} {tL : Option ℕ} {par la : Bool} {okM : M → Bool}
    {Bad : (unifSpec + specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain → Bool}
    (hBadSend : ∀ Pt m r, Bad (.inr (.inl (.inl (.inl (.inl (.inl (Pt, m, r))))))) = false → okM m = true)
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    (hSafe : BucketPredSafe q Δbucket qep tL par okM P) (hΔb : 2 ≤ Δbucket)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q)
    (hbad : A.IsQueryBoundP (fun x => Bad x = true) 0) :
    (redFSAuthDFPaperMultiBucket (q + 1) cka prng fs lam Δcka Δbucket qep la tL par A).IsQueryBoundP
      (fun x => P x = true) 0 :=
  bucketCore_zeroBound_gen hBadSend hSafe hΔb cka prng fs lam
    (hooksFSMultiDFBucketPaper (q + 1) cka prng fs Δcka Δbucket qep tL par la)
    (fun hqpos => paper_zeroHooks hSafe hqpos hΔb cka prng fs)
    (withWinEpDF (fun c => c.1.1) (fun es => es.g.win)
      (implEDFPaperBucketRaw (hooksFSMultiDFBucketPaper (q + 1) cka prng fs Δcka Δbucket qep tL par la)
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfgGen Δbucket tL par)))
    (fun t st h => withWinEpDF_zeroBound _ _ _ t st h)
    A hq hbad
    (fun r => match r with | none => false | some (_, st) => if la then st.1.h.lfWin else _root_.CryptoGames.SM.Construction.DeliverForge.authOutBucket (2 + Δcka) tL st)
    _ (by
      unfold redFSAuthDFPaperMultiBucket redFSAuthDFPaperMultiBucketGen engRunDFPaperBucket implEDFPaperBucket
      rw [bind_assoc]; congr 1; funext ⟨vs, h⟩; rcases vs with _ | ⟨vA, vB⟩
      · simp
      · simp only [bind_assoc, pure_bind]; congr 4)

/-- Generic zero-query bound on `redFSAuthDFPaperMultiBucketMode` for any predicate `P` satisfying
`BucketPredSafe`. -/
theorem redFSAuthDFPaperMultiBucketMode_zeroPost_gen
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    {q Δcka Δbucket qep : ℕ} {gMain : Bool} {tL : Option ℕ} {par la : Bool} {okM : M → Bool}
    {Bad : (unifSpec + specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain → Bool}
    (hBadSend : ∀ Pt m r, Bad (.inr (.inl (.inl (.inl (.inl (.inl (Pt, m, r))))))) = false → okM m = true)
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    (hSafe : BucketPredSafe q Δbucket qep tL par okM P) (hΔb : 2 ≤ Δbucket)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q)
    (hbad : A.IsQueryBoundP (fun x => Bad x = true) 0) :
    (redFSAuthDFPaperMultiBucketMode (q + 1) cka prng fs lam Δcka Δbucket qep gMain la tL par A).IsQueryBoundP
      (fun x => P x = true) 0 :=
  bucketCore_zeroBound_gen hBadSend hSafe hΔb cka prng fs lam
    (hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs Δcka Δbucket qep gMain tL par la)
    (fun hqpos => paperMode_zeroHooks hSafe hqpos hΔb cka prng fs)
    (withWinEpDFMode gMain isHonestHdrFSMultiDFBucket (fun vp => vp.tcur)
      (implEDFPaperBucketRaw (hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs Δcka Δbucket qep gMain tL par la)
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfgGen Δbucket tL par)))
    (fun t st h => withWinEpDFMode_zeroBound gMain _ _ _ t st h)
    A hq hbad
    (fun r => match r with | none => false | some (_, st) => if la then st.1.h.lfWin else _root_.CryptoGames.SM.Construction.DeliverForge.authOutBucket (2 + Δcka) tL st)
    _ (by
      unfold redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeGen engRunDFPaperBucketMode implEDFPaperBucketMode
      rw [bind_assoc]; congr 1; funext ⟨vs, h⟩; rcases vs with _ | ⟨vA, vB⟩
      · simp
      · simp only [bind_assoc, pure_bind]; congr 4)

section LibsignalBridges

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)

private theorem bucketSlotAt_ne_inactive {q Δbucket qep t0 sIdx idx : ℕ} {tL : Option ℕ} {par : Bool}
    (hSlot : BucketSlotAt q Δbucket qep tL par t0 sIdx)
    (hinact : q = 0 ∨ idx ≥ ((qep + 2) - healEpoch tL) * q ∨
      inStage2BucketGen Δbucket tL par (healEpoch tL + idx / q) = false) :
    sIdx ≠ idx := by
  rintro rfl
  rcases hinact with rfl | hge | hfb
  · simp [BucketSlotAt] at hSlot
  · exact Nat.not_le_of_gt hSlot.1 hge
  · rw [hSlot.2.1, hSlot.2.2] at hfb; exact Bool.noConfusion hfb

private theorem isQueryBoundP_false_zero {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp spec α) : oa.IsQueryBoundP (fun _ => (false : Bool) = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact isQueryBoundP_pure _ _ 0
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun y => ih y⟩

/-- Inactive-slot `0`-query bound on `redFSAuthDFPaperMultiBucket`: if `q = 0`, or
`idx ≥ ((qep + 2) - healEpoch tL) * q`, or epoch `healEpoch tL + idx / q` is outside the `(tL, par)`
bucket (`inStage2BucketGen Δbucket tL par (healEpoch tL + idx / q) = false`), session `idx`
receives `0` queries. -/
theorem redFSAuthDFPaperMultiBucket_inactive_isQueryBoundP_zero
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q Δcka Δbucket qep : ℕ) (hΔb : 2 ≤ Δbucket := by omega) (tL : Option ℕ) (par la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) (idx : ℕ)
    (hinact : q = 0 ∨ idx ≥ ((qep + 2) - healEpoch tL) * q ∨
      inStage2BucketGen Δbucket tL par (healEpoch tL + idx / q) = false) :
    (redFSAuthDFPaperMultiBucket (q + 1) (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep la tL par A).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = idx)) = true) 0 := by
  have hSafe : BucketPredSafe
      (SS := _root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (RS := _root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
      (T := Pt) (M := LibsignalMsgPublicPart × Plain ℓ)
      (E := ℕ × _root_.CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
      q Δbucket qep tL par (fun _ => true)
      (fun x => match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = idx)) :=
    { inl_false := fun _ => rfl
      corrupt_false := fun _ _ hS => by simp [bucketSlotAt_ne_inactive hS hinact]
      transmit_false := fun _ _ _ hS _ => by simp [bucketSlotAt_ne_inactive hS hinact]
      challenge_false := fun _ _ _ _ hS _ _ => by simp [bucketSlotAt_ne_inactive hS hinact]
      deliver_false := fun _ _ _ hS => by simp [bucketSlotAt_ne_inactive hS hinact]
      inject_false := fun _ _ _ hS => by simp [bucketSlotAt_ne_inactive hS hinact] }
  exact redFSAuthDFPaperMultiBucket_zeroPost_gen
    (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam
    (Bad := fun _ => false) (fun _ _ _ _ => rfl) hSafe hΔb A hq
    (isQueryBoundP_false_zero A)

end LibsignalBridges

end

end Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti
