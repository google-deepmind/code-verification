/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGEvalHooks
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGSplitEvalHooks
import Computational.Proofs.ReductionDsl.SM.DeliverForgeBucketSimEval
import Computational.Proofs.ReductionDsl.Notation

set_option autoImplicit false
set_option linter.unusedSectionVars false

public section

open OracleSpec OracleComp

namespace CryptoGames.SM.Construction

open ReductionDsl
open scoped Computational.Proofs.ReductionDsl.Notation
open CryptoGames.CKA CryptoGames.PRFPRNG CryptoGames.FSAEAD CryptoGames.SM CryptoGames.SM.Engine
open Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGSplitEvalHooks
  (initPRNGBucketRaw initPRNGBucketHybridEStateC_eval simulateQ_sampleT_run_bucket
   rootPRNGBucketHybrid_zero_support_some initPRNGBucketRaw_inv initPRNGBucketRaw_vrInv
   prngBucketHBoundedStep prngBucketHBoundedStep_mono)

section HooksPRNGBucketEval

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
local notation "Sev" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
variable {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "OOev" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local notation "pbRedEsTyEv" => @prngBucketRedEsTy KC Γ CCoins T I KR RSt K SS RS M E

local notation "hkPBC" =>
  hooksPRNGBucketParPaperC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
    (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)

local notation "dfProg" =>
  redPRNGAuthDFBucketHybridProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)

local notation "dfPaperProg" =>
  redPRNGAuthDFPaperBucketHybridProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)

private theorem vSend_prngBucket_bounded [DecidableEq T] [DecidableEq I] [Inhabited E]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {HBounded HBoundedPost : DeliverForge.PRNGBucketState T RSt K I → Prop} {VROk : RS → Prop}
    (hHk : HooksCAgrees prngBucketHsEnc HBounded (HBoundedPost := HBoundedPost) (VROk := VROk)
      (hkPBC L B Δbucket qep tL par t) (DeliverForge.hooksPRNGBucketHybridGen cka prng fs Δbucket qep tL par t))
    (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party)
    (s : VP Γ T (Option RSt) SS RS) (msg : M) (pair : Option (M × M)) (r : Option CCoins)
    (h : DeliverForge.PRNGBucketState T RSt K I) (hHB : HBounded h) :
    ∀ res ∈ support
      ((vSend (DeliverForge.hooksPRNGBucketHybridGen cka prng fs Δbucket qep tL par t)
        ctx P s msg pair r).run h),
      HBoundedPost res.2 := by
  intro res hmem
  rw [vSend_eq_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨s₁?, h₁⟩, hstep1, hmem⟩ := hmem
  have hHB₁ := vSendStep1_bounded prngBucketHsEnc HBounded _ _ hHk ctx P s r h hHB (s₁?, h₁) hstep1
  rcases s₁? with _ | s₁
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hHB₁
  · cases hvs : s₁.vS <;>
    · simp only [hvs, DeliverForge.hooksPRNGBucketHybridGen, StateT.run_pure,
        pure_bind, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact hHB₁

@[local simp]
private theorem run_commitE_prngBucketGen
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (s : Ctx Γ T (Option RSt) SS RS M E) (P : Party)
    (old new : VP Γ T (Option RSt) SS RS) (pos : SM.Pos)
    (es : EState (VP Γ T (Option RSt) SS RS) M (Header T × E)
      (DeliverForge.PRNGBucketState T RSt K I)) :
    (commitE (DeliverForge.hooksPRNGBucketHybridGen cka prng fs Δbucket qep tL par t)
      s P old new pos).run es =
      pure (some (s.accept P new pos), es) := by
  simp [commitE, DeliverForge.hooksPRNGBucketHybridGen]

private theorem reveal_prngBucket_fTable_eq [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (g : Ctx Γ T (Option RSt) SS RS M E) (P : Party)
    (h : DeliverForge.PRNGBucketState T RSt K I)
    {revRes : Option (PartyState Γ T RSt SS RS)} {h₁ : DeliverForge.PRNGBucketState T RSt K I}
    (hrev : (revRes, h₁) ∈ support
      (((DeliverForge.hooksPRNGBucketHybridGen cka prng fs Δbucket qep tL par t).reveal g P (g.st P)).run h)) :
    h₁.fTable = h.fTable := by
  dsimp only [DeliverForge.hooksPRNGBucketHybridGen] at hrev
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hrev
  rcases hR : DeliverForge.resolveCorrRoot h (g.st P).tcur (g.st P).root with _ | σ <;>
    simp only [hR] at hrev
  · by_cases hc0 : (!DeliverForge.postLeak tL g && h.corrRoot.isNone &&
        !decide ((g.st P).tcur < healEpoch tL) &&
        ((g.st P).tcur == max (g.epoch .A) (g.epoch .B))) = true
    · simp only [hc0, ↓reduceIte, StateT.run_bind, DeliverForge.liftPBucket, StateT.run_lift,
        bind_assoc, pure_bind, mem_support_bind_iff] at hrev
      obtain ⟨σ?, _, hrev⟩ := hrev
      rcases σ? with _ | σOut
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hrev; cases hrev; rfl
      · by_cases hlc : h.lc.isNone = true <;>
          simp only [hlc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify,
            StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hrev <;>
          cases hrev <;> rfl
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hrev; cases hrev; rfl
  · by_cases hc1 : (!decide ((g.st P).tcur < healEpoch tL) && h.corrRoot.isNone) = true <;>
      by_cases hc2 : (!DeliverForge.postLeak tL g && h.lc.isNone &&
          !decide ((g.st P).tcur < healEpoch tL)) = true <;>
      simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify,
        StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hrev <;>
      cases hrev <;> rfl

private theorem implEDFBucketRawChoice_prngBucket_bounded (paper : Bool)
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B Δ Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) (cfg : Config M)
    {m : ℕ} {VROk : RS → Prop}
    (hHk : HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep L (m + 1))
      (HBoundedPost := prngBucketHBoundedStep L m) (VROk := VROk)
      (hkPBC L B Δbucket qep tL par t) (DeliverForge.hooksPRNGBucketHybridGen cka prng fs Δbucket qep tL par t))
    (q : (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γ T (Option RSt) SS RS) M (Header T × E)
      (DeliverForge.PRNGBucketState T RSt K I))
    (hHB : prngBucketHBoundedStep L (m + 1) es.h) :
    ∀ res ∈ support
      (((if paper then
          DeliverForge.implEDFPaperBucketRaw
            (DeliverForge.hooksPRNGBucketHybridGen cka prng fs Δbucket qep tL par t)
            Δ qep maxSkip cfg (.inr q)
        else
          DeliverForge.implEDFBucketRaw
            (DeliverForge.hooksPRNGBucketHybridGen cka prng fs Δbucket qep tL par t)
            Δ qep maxSkip cfg (.inr q))).run es),
      prngBucketHBoundedStep L m res.2.h := by
  have hMono := prngBucketHBoundedStep_mono (Nat.le_succ m) hHB
  intro res hmem
  rcases q with ((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · cases paper <;>
    · change res ∈ support ((DeliverForge.transmitEBucket _ Δ qep (P, msg, r)).run es) at hmem
      unfold DeliverForge.transmitEBucket abortE at hmem
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hMono
      · rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
        · simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hMono
        · simp only [hep, run_liftH_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨vsRes, h₁⟩, hvs, hmem⟩ := hmem
          have hHB₁ := vSend_prngBucket_bounded cka prng fs L B Δbucket qep tL par t hHk
            s₁ P (s₁.st P) msg none r es.h hHB (vsRes, h₁) hvs
          rcases vsRes with _ | ⟨st', ct⟩ <;>
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hHB₁
  · cases paper <;>
    · change res ∈ support ((DeliverForge.challEBucket (P, m₀, m₁, r)).run es) at hmem
      simp only [DeliverForge.challEBucket, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact hMono
  · cases paper <;>
    · change res ∈ support ((deliverE _ maxSkip cfg (P, c)).run es) at hmem
      unfold deliverE abortE at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hMono
      · rcases hin : es.g.inTransit P.other c with _ | r
        · simp only [hin, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hMono
        · simp only [hin, run_liftH_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨vrRes, h₁⟩, hvr, hmem⟩ := hmem
          have hHB₁ := vRecv_bounded prngBucketHsEnc (prngBucketHBoundedStep L (m + 1)) _ _ hHk
            es.g P (es.g.st P) c (some r) es.h hHB (vrRes, h₁) hvr
          rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hHB₁
          · dsimp only at hmem; split_ifs at hmem <;>
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hHB₁
          · dsimp only at hmem
            simp only [StateT.run_bind, run_commitE_prngBucketGen, StateT.run_modify,
              StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hHB₁
  · cases paper <;>
    · change res ∈ support ((injectE _ Δ qep cfg (P, c)).run es) at hmem
      unfold injectE abortE at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hMono
      · simp only [run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨vrRes, h₁⟩, hvr, hmem⟩ := hmem
        have hHB₁ := vRecv_bounded prngBucketHsEnc (prngBucketHBoundedStep L (m + 1)) _ _ hHk
          es.g P (es.g.st P) c none es.h hHB (vrRes, h₁) hvr
        rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hHB₁
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hHB₁
        · dsimp only at hmem; split_ifs at hmem <;>
          · simp only [StateT.run_bind, run_commitE_prngBucketGen, StateT.run_modify,
              StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hHB₁
  · cases paper <;>
    · first
        | (change res ∈ support ((DeliverForge.corrEBucket _ P).run es) at hmem; unfold DeliverForge.corrEBucket abortE at hmem)
        | (change res ∈ support ((DeliverForge.corrEPaperBucket _ P).run es) at hmem; unfold DeliverForge.corrEPaperBucket abortE at hmem)
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hMono
      · simp only [run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨revRes, h₁⟩, hrev, hmem⟩ := hmem
        have hf₁ := reveal_prngBucket_fTable_eq cka prng fs Δbucket qep tL par t es.g P es.h hrev
        have hMono1 : prngBucketHBoundedStep L m h₁ := fun τ => by
          simpa only [prngBucketHBoundedStep, hf₁] using hMono τ
        rcases revRes with _ | stOut <;>
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hMono1
  · cases paper <;>
    · change res ∈ support ((DeliverForge.deliverForgeE _ Δ qep cfg (P, c, c')).run es) at hmem
      unfold DeliverForge.deliverForgeE abortE at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hMono
      · rcases hin : es.g.inTransit P.other c with _ | r
        · simp only [hin, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hMono
        · simp only [hin] at hmem; split_ifs at hmem
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hMono
          · simp only [run_liftH_bind, mem_support_bind_iff] at hmem
            obtain ⟨⟨vrRes, h₁⟩, hvr, hmem⟩ := hmem
            have hHB₁ := vRecv_bounded prngBucketHsEnc (prngBucketHBoundedStep L (m + 1)) _ _ hHk
              es.g P (es.g.st P) c' none es.h hHB (vrRes, h₁) hvr
            rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hHB₁
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hHB₁
            · dsimp only at hmem; split_ifs at hmem <;>
              · simp only [StateT.run_bind, run_commitE_prngBucketGen, StateT.run_modify,
                  StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hHB₁

private theorem redPRNGAuthDFBucketHybridProg_eval_eq_bind_initPRNGBucketRaw_vr_gen
    (paper : Bool)
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {VROkStep : ℕ → RS → Prop}
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    (hDefaultE : defaultE = default)
    (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hVRHk : HooksVRInv VROkStep (DeliverForge.hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : DeliverForge.SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : DeliverForge.MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤ B_q) :
    ((if paper then dfPaperProg L B Δcka qep fs.maxSkip tL par t
      else dfProg L B Δcka qep fs.maxSkip tL par t).eval (fun _ => A) ()) =
      (do
        let es₀ ← initPRNGBucketRaw cka prng fs lam (3 + Δcka) tL par t false
        let (_, st) ←
          (simulateQ
            (if paper then
              DeliverForge.implEDFPaperBucket
                (DeliverForge.hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t)
                (2 + Δcka) qep fs.maxSkip (DeliverForge.bucketAuthCfg Δcka tL par)
            else
              DeliverForge.implEDFBucket
                (DeliverForge.hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t)
                (2 + Δcka) qep fs.maxSkip (DeliverForge.bucketAuthCfg Δcka tL par))
            A).run (es₀, none)
        return (if paper then DeliverForge.authOutBucketPaperAt (2 + Δcka) tL t st
          else DeliverForge.authOutBucket (2 + Δcka) tL st)) := by
  have hA' : A.IsQueryBoundP
      (isGameQuery (G := SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) qAdv :=
    hA.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [isGameQuery]
  have hHk : ∀ {m : ℕ}, HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep L (m + 1))
      (HBoundedPost := prngBucketHBoundedStep L m) (VROk := VROkStep B_q)
      (hkPBC L B (3 + Δcka) qep tL par t)
      (DeliverForge.hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t) :=
    fun {m} => hooksPRNGBucketParPaperC_agrees_vr
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (prngInit := prngInit)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampI := sampI)
      cka prng fs L B (3 + Δcka) qep tL par t
      hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv heqT heqI hSampCCoins hSampK
      (fun k => hVRHk.mono (Nat.zero_le B_q) (hInitR k)) hFsB
  have hInit := initPRNGBucketHybridEStateC_eval
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampCCoins := sampCCoins)
    (sampI := sampI)
    cka prng fs hInitA hInitB hPrngUp heqI hFsInitS hFsInitR hSampKC hSampK
    L (3 + Δcka) tL par t (Expr.bool (O := OOev) false) (Env.cons (t := (.unit : Ty Sev)) () .nil)
  let vpE := vpTblEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (T := T) (I := I)
    (KR := KR) (RSt := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
    (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss) (rsvT := .base .rs)
  have hVp : prngVpEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (K := K) = vpE := rfl
  cases paper <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    try unfold CostedReduction.eval redPRNGAuthDFBucketHybridProg redPRNGAuthDFBucketHybridProgGen CostedReduction.impl
    try unfold CostedReduction.eval redPRNGAuthDFPaperBucketHybridProg redPRNGAuthDFPaperBucketHybridProgGen CostedReduction.impl
    dsimp only; rw [eval_bind, hInit, hVp]
    simp only [bind_map_left, eval_ret, Expr.eval, Expr.v0, Env.get_cons_zero, bind_assoc, pure_bind]
    refine OracleComp.bind_congr_of_forall_mem_support
      (initPRNGBucketRaw cka prng fs lam (3 + Δcka) tL par t false) fun es₀ hes₀ => ?_
    have ⟨hInv₀, _, hHB₀'⟩ := initPRNGBucketRaw_inv cka prng fs lam (3 + Δcka) tL par t false hqB hB1 hBB es₀ hes₀
    have hHB₀ : prngBucketHBoundedStep L qAdv es₀.h := hHB₀'
    have hVR₀ := initPRNGBucketRaw_vrInv (B := B_q) (qAdv := qAdv)
      cka prng fs lam (3 + Δcka) tL par t false (fun k => hVRHk.mono (Nat.zero_le _) (hInitR k)) es₀ hes₀
  · have ⟨hSim, hSimInv⟩ := Engine.simulateQ_implEDFBucket_vr_eq hDefaultE (fun _ => rfl)
      prngBucketHsEnc (prngBucketHBoundedStep L) (fun hm hHB => prngBucketHBoundedStep_mono hm hHB)
      (hooksPRNGBucketParPaperC L B (3 + Δcka) qep tL par t)
      (DeliverForge.hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t)
      L B_q (2 + Δcka) qep fs.maxSkip hHk hVRHk
      (bucketParPaperAuthCfgEC (3 + Δcka) tL par) (DeliverForge.bucketAuthCfg Δcka tL par)
      (bucketParPaperAuthCfgEC_agrees Δcka tL par) rfl heqT heqM heqE
      (fun {m} q es hHB _ =>
        implEDFBucketRawChoice_prngBucket_bounded false cka prng fs L B (2 + Δcka) (3 + Δcka)
          qep fs.maxSkip tL par t (DeliverForge.bucketAuthCfg Δcka tL par) hHk q es hHB)
      hA' es₀ none hHB₀ hInv₀ hVR₀
    refine Eq.trans (congrArg (fun m => m >>= _) hSim) ?_
    rw [bind_map_left]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨b', es', winEp'⟩ hes' => ?_
    obtain ⟨_, hInv', _⟩ := hSimInv (b', es', winEp') hes'
    have hBnd' := hInv'.toBoundedEngine
    dsimp only [Prod.map, id]; rw [eval_bind_ret, eval_caseOpt]
    rcases winEp' with _ | tWin
    · rfl
    · set ρ₂ := Env.cons (t := .nat) tWin
        (Env.cons (t := pbRedEsTyEv) (esEnc vpTblEnc prngBucketHsEnc es', some tWin)
          (Env.cons (t := pbRedEsTyEv) (esEnc vpTblEnc prngBucketHsEnc es', some tWin)
            (Env.cons (t := (.bool : Ty Sev)) b' .nil)))
      change (Comp.ret _).eval ρ₂ = _; rw [eval_ret]; congr 1
      have hAuth := cAuthOKE_eval (vpEncFn := vpTblEnc) (O' := OOev) L (2 + Δcka)
        (optNatLit tL) (.var Var.zero) (esG (.fst .v1)) ρ₂ es'.g hBnd'.leaks_le hBnd'.corrs_le rfl
      have htL : (optNatLit (O' := OOev) tL).eval ρ₂ = tL := by cases tL <;> rfl
      have hAb : (esAbort (O' := OOev) (.fst .v1)).eval ρ₂ = es'.abort := rfl
      have hW : (cGsWin (O' := OOev) (esG (.fst .v1))).eval ρ₂ = es'.g.win := rfl
      unfold DeliverForge.authOutBucket authOut
      simp only [Expr.eval, hAb, hW, hAuth, htL, Bool.and_assoc]; rfl
  · have ⟨hSim, hSimInv⟩ := Engine.simulateQ_implEDFPaperBucket_vr_eq hDefaultE (fun _ => rfl)
      prngBucketHsEnc (prngBucketHBoundedStep L) (fun hm hHB => prngBucketHBoundedStep_mono hm hHB)
      (hooksPRNGBucketParPaperC L B (3 + Δcka) qep tL par t)
      (DeliverForge.hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t)
      L B_q (2 + Δcka) qep fs.maxSkip hHk hVRHk
      (bucketParPaperAuthCfgEC (3 + Δcka) tL par) (DeliverForge.bucketAuthCfg Δcka tL par)
      (bucketParPaperAuthCfgEC_agrees Δcka tL par) rfl heqT heqM heqE
      (fun {m} q es hHB _ =>
        implEDFBucketRawChoice_prngBucket_bounded true cka prng fs L B (2 + Δcka) (3 + Δcka)
          qep fs.maxSkip tL par t (DeliverForge.bucketAuthCfg Δcka tL par) hHk q es hHB)
      hA' es₀ none hHB₀ hInv₀ hVR₀
    refine Eq.trans (congrArg (fun m => m >>= _) hSim) ?_
    rw [bind_map_left]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨b', es', winEp'⟩ hes' => ?_
    obtain ⟨_, hInv', _⟩ := hSimInv (b', es', winEp') hes'
    have hBnd' := hInv'.toBoundedEngine
    dsimp only [Prod.map, id]; rw [eval_bind_ret, eval_caseOpt]
    rcases winEp' with _ | tWin
    · rfl
    · set ρ₂ := Env.cons (t := .nat) tWin
        (Env.cons (t := pbRedEsTyEv) (esEnc vpTblEnc prngBucketHsEnc es', some tWin)
          (Env.cons (t := pbRedEsTyEv) (esEnc vpTblEnc prngBucketHsEnc es', some tWin)
            (Env.cons (t := (.bool : Ty Sev)) b' .nil)))
      change (Comp.ret _).eval ρ₂ = _; rw [eval_ret]; congr 1
      have hAuth := cAuthOKE_eval (vpEncFn := vpTblEnc) (O' := OOev) L (2 + Δcka)
        (optNatLit tL) (.var Var.zero) (esG (.fst .v1)) ρ₂ es'.g hBnd'.leaks_le hBnd'.corrs_le rfl
      have htL : (optNatLit (O' := OOev) tL).eval ρ₂ = tL := by cases tL <;> rfl
      have hAb : (esAbort (O' := OOev) (.fst .v1)).eval ρ₂ = es'.abort := rfl
      have hW : (cGsWin (O' := OOev) (esG (.fst .v1))).eval ρ₂ = es'.g.win := rfl
      have hLc : (prngBucketHsLc (O := OOev) (esH (.fst .v1))).eval ρ₂ = es'.h.lc := rfl
      unfold DeliverForge.authOutBucketPaperAt DeliverForge.authOutBucketPaper DeliverForge.authOutBucket authOut
      simp only [Expr.eval, hAb, hW, hAuth, htL, hLc]
      rcases es'.h.lc with _ | e
      · simp only [Bool.and_assoc]; rfl
      · have hρ₂ : ρ₂.get Var.zero = tWin := rfl
        simp only [Env.get_cons_zero, hρ₂, Bool.and_assoc]
        have hle : (!@decide (e < t) (Nat.decLt e t)) = decide (t ≤ e) := by
          by_cases h : e < t <;> simp [h, Nat.not_lt.mp]
        exact congrArg (fun b => !es'.abort && (es'.g.win && (authLosingConditionsAvoided (2 + Δcka) tL tWin es'.g && b)))
          ((congrArg (fun d => !@decide (e < t) d) (Subsingleton.elim _ (Nat.decLt e t))).trans hle)

private theorem redPRNGAuthDFBucketHybridProg_advantage_vr_gen
    (paper : Bool)
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {VROkStep : ℕ → RS → Prop}
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    (hDefaultE : defaultE = default)
    (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hVRHk : HooksVRInv VROkStep (DeliverForge.hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : DeliverForge.SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : DeliverForge.MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤ B_q) :
    PRFPRNG.advantage prng
      ((if paper then dfPaperProg L B Δcka qep fs.maxSkip tL par t
        else dfProg L B Δcka qep fs.maxSkip tL par t).eval (fun _ => A) ()) =
      PRFPRNG.advantage prng
        (if paper then DeliverForge.redPRNGAuthDFPaperBucketHybrid cka prng fs lam Δcka qep tL par t A
         else DeliverForge.redPRNGAuthDFBucketHybrid cka prng fs lam Δcka qep tL par t A) := by
  have hEval := redPRNGAuthDFBucketHybridProg_eval_eq_bind_initPRNGBucketRaw_vr_gen paper
    (prngInit := prngInit) (lam := lam) (sampKR := sampKR) (sampI := sampI)
    cka prng fs L B B_q Δcka qep tL par t
    hInitA hInitB hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv
    heqT heqI heqM heqE hDefaultE hSampKC hSampCCoins hSampK
    hVRHk hInitR hFsB hB1 hBB A qAdv hA hqB
  have hGame : PRFPRNG.game prng
      ((if paper then dfPaperProg L B Δcka qep fs.maxSkip tL par t
        else dfProg L B Δcka qep fs.maxSkip tL par t).eval (fun _ => A) ()) =
      PRFPRNG.game prng
        (if paper then DeliverForge.redPRNGAuthDFPaperBucketHybrid cka prng fs lam Δcka qep tL par t A
         else DeliverForge.redPRNGAuthDFBucketHybrid cka prng fs lam Δcka qep tL par t A) := by
    unfold PRFPRNG.game; refine bind_congr fun b_prng => ?_
    have hBr : PRFPRNG.branch prng b_prng
        ((if paper then dfPaperProg L B Δcka qep fs.maxSkip tL par t
          else dfProg L B Δcka qep fs.maxSkip tL par t).eval (fun _ => A) ()) =
        PRFPRNG.branch prng b_prng
          (if paper then DeliverForge.redPRNGAuthDFPaperBucketHybrid cka prng fs lam Δcka qep tL par t A
           else DeliverForge.redPRNGAuthDFBucketHybrid cka prng fs lam Δcka qep tL par t A) := by
      rw [hEval]; cases paper <;> simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals
        try unfold DeliverForge.redPRNGAuthDFBucketHybrid DeliverForge.engRunDFBucket
        try unfold DeliverForge.redPRNGAuthDFPaperBucketHybrid DeliverForge.redPRNGAuthDFPaperBucketHybridAt DeliverForge.engRunDFPaperBucket
        unfold PRFPRNG.branch DeliverForge.initPRNGBucketHybrid initPRNGBucketRaw
        refine bind_congr fun kr => ?_
        rw [StateT.run'_eq, StateT.run'_eq]; refine congrArg (Prod.fst <$> ·) ?_
        simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_sampleT_run_bucket,
          bind_assoc, pure_bind]
        refine bind_congr fun kc => ?_
        refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨step, h₀⟩, sp⟩ hmem => ?_
        obtain ⟨σv, k, rfl⟩ := rootPRNGBucketHybrid_zero_support_some (T := T)
          prng (3 + Δcka) tL par t lam kr b_prng step h₀ sp hmem
        simp [StateT.run_pure, simulateQ_pure]; rfl
    unfold PRFPRNG.branch at hBr; simp only [← bind_assoc]
    exact congrArg (· >>= fun b' => pure (b_prng == b')) hBr
  unfold PRFPRNG.advantage; rw [hGame]

theorem redPRNGAuthDFBucketHybridProg_advantage_vr_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {VROkStep : ℕ → RS → Prop}
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    (hDefaultE : defaultE = default)
    (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hVRHk : HooksVRInv VROkStep (DeliverForge.hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : DeliverForge.SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : DeliverForge.MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤ B_q) :
    PRFPRNG.advantage prng
      ((redPRNGAuthDFBucketHybridProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
          (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
          (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
          (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
          (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
          (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK)
          L B Δcka qep fs.maxSkip tL par t).eval (fun _ => A) ()) =
      PRFPRNG.advantage prng
        (DeliverForge.redPRNGAuthDFBucketHybrid cka prng fs lam Δcka qep tL par t A) :=
  redPRNGAuthDFBucketHybridProg_advantage_vr_gen false
    (prngInit := prngInit) (lam := lam) (sampKR := sampKR) (sampI := sampI)
    cka prng fs L B B_q Δcka qep tL par t
    hInitA hInitB hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv
    heqT heqI heqM heqE hDefaultE hSampKC hSampCCoins hSampK
    hVRHk hInitR hFsB hB1 hBB A qAdv hA hqB

theorem redPRNGAuthDFPaperBucketHybridProg_advantage_vr_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {VROkStep : ℕ → RS → Prop}
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    (hDefaultE : defaultE = default)
    (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hVRHk : HooksVRInv VROkStep (DeliverForge.hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : DeliverForge.SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : DeliverForge.MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤ B_q) :
    PRFPRNG.advantage prng
      ((redPRNGAuthDFPaperBucketHybridProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
          (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
          (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
          (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
          (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
          (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK)
          L B Δcka qep fs.maxSkip tL par t).eval (fun _ => A) ()) =
      PRFPRNG.advantage prng
        (DeliverForge.redPRNGAuthDFPaperBucketHybrid cka prng fs lam Δcka qep tL par t A) :=
  redPRNGAuthDFBucketHybridProg_advantage_vr_gen true
    (prngInit := prngInit) (lam := lam) (sampKR := sampKR) (sampI := sampI)
    cka prng fs L B B_q Δcka qep tL par t
    hInitA hInitB hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv
    heqT heqI heqM heqE hDefaultE hSampKC hSampCCoins hSampK
    hVRHk hInitR hFsB hB1 hBB A qAdv hA hqB

end HooksPRNGBucketEval

end CryptoGames.SM.Construction
