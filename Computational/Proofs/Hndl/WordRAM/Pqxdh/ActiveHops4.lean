/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4Base  -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.HndlInSec
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Rnd
public import Computational.Proofs.Hndl.Pqxdh.Hop4Base  -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic

/-!
# Active Creation-Order HNDL Security: Hop 4 Zero-Bias & Master Bound (`ActiveHops4`)

Untrusted, proof-side only (`std3` axioms only). Completes the active creation-order post-quantum
HNDL handshake security reduction with **zero `badCt` / zero `InSecKemShCr`**:

1. **Factor-of-1 abort-on-bad bias reduction & early-abort rich simulator (§1):**
   Proves `boolBias_le_pr_bad_of_aborted_zero` (yielding exact factor `1` on `badPk` and `badDh2`
   matching `HeadlineHndlAbstract.pqxdhHndlKeyIndBoundActive`), defines `richOutcome` and
   `simAbortRich`, and proves `evalDistEq_richOutcome_eq_simAbortRich`.
2. **Deferred `secb`-independent simulator `activeDefStep` / `simAbortDef` (§2):**
   Wraps `(stBase : ActiveCoreState S, meta : Hop4Meta S)` with deferred `prfTags`, `randKeys`,
   `knownLeak`, `knownTestReal`, and `knownTestRand` materialized via `Hop4Base.fillList`, reusing
   all 6 algebraic partner-tag lemmas from `ActiveHops4Base` directly via `richInv_assembleState_of_same_keys`.
3. **Hop 4 final bound (`active_hop4_prf_final_bound`, §3):**
   `𝒟[F_M].boolBias ≤ M_spk*(M_spk-1)/2^256 + M_send*(M_send-1)/2^251`.
4. **Master 3-mode active security theorem (`hndlMode_security_active`, §4):**
   Combines `M = 0` (`ActiveHops0`), Hop 0 (`ActiveHops0`), Hop 2 (`ActiveHops23`), `H_M = F_0`
   (`ActiveHops23`), Hop 3 (`ActiveHops23`), and Hop 4 (`ActiveHops4`) into verbatim
   `pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ (KemIndCca ...) (HkdfPrf ...) 0`, plus the
   3 mode corollaries (`keyInd1KeyHndl_le_active`, `keyInd1KeyHybrid_le_active`, `compCliHndl_le_active`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open MeasureTheory (Measure measure_ne_top)
open OracleComp.ProgramLogic (wp wp_pure wp_bind wp_add wp_mono wp_mono_of_support)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey HandshakeHdr
  KemDeltaCorrect KeyIndAdversary KeyIndQuery KeyIndResponse PreKeyBundleInput Primitives
  QueryBudget SessionId Setup activeSendCount activeSpkCount buildSecrets
  keyIndSpec sampleBytes32 sampleDRKey96 sampleKemKeyGen sampleRandom64 word256ToBytes)
open _root_.SignalPqxdh.Hndl (HkdfPrf KemIndCca KeyInd1KeyHndl)
open _root_.SignalPqxdh.Security (kemDecapsFailureTerm)
open _root_.SignalPqxdh.Security.Abstract (KeyInd1KeyHybrid
  pqxdhHndlKeyIndAdvantageBoundActiveδ pqxdhHndlKeyIndBoundActive)
open Computational.Proofs.GameHop.Advantage (boolBias_le_add_two_mul_boolDist boolBias_uniformBool)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support evalDistEq_uniformBool_beq)
open Computational.Proofs.Hndl.Pqxdh.Hop4Base (evalDistEq_bind_bind_swap evalDistEq_bind_const
  fillList fillList_congr_known fillList_cons_fresh fillList_cons_known
  fillList_find?_eq_none_of_not_mem fillList_find?_isSome_of_mem fillList_find?_of_known
  fillList_keys fillList_update_known)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (evalDist_bind_true_eq_wp
  evalDist_pure_true_eq_ite)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (activeMSend activeMSpk)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval (ActiveCoreState ActiveInitSess
  ActiveKemSlot ActivePKeys ActivePrfEntry ActiveRespSess ActiveSpk DhTuple activeAcceptCore
  activeAllTestedClean activeAllTestedCleanMode activeCheckBundleProv activeDispatch
  activeFindHonestPrin activeFindPrfCache activeFirstSlot activeInitiateCore
  activeIsHonestUncorrupted activeKoskBundleOk activeKoskSenderOk activeResolveSigPk
  dslHkdfPrfAdv dslKemCcaAdv genNormalSlotsLean)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops0 (activeKemHybridExp activePrfHybridExp
  evalDist_hndlModeExp_eq_activeKemHybrid0 hndlModeExp hndlModeExp_eq_compCliHndl
  hndlModeExp_eq_keyInd1KeyHndl hndlModeExp_eq_keyInd1KeyHybrid
  hndlMode_boolBias_eq_zero_of_M_eq_zero)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops23 (active_hop2_kemCca_bound
  active_hop3_hkdfPrf_bound evalDist_activeKemHybridM_eq_activePrfHybrid0)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4Base (ActiveTag Hop4Meta RichInv
  activePrfRichImpl activePrfRichRun activePrfRichStep activePrfRichStep_preserves_richInv
  backward_partner_tag evalDist_activePrfHybridM_eq_rich find?_eq_some_of_mem_map_nodup
  forward_partner_tag forward_partner_tag_of_tag init_pKeys_inj init_tag_inj
  init_tag_isSome_of_pqspkHon isDeadRich isDeadRich_empty isDeadRich_imp_bad_or_unclean
  isDeadRich_mono mem_unique_of_map_nodup pr_rich_badDh2_le pr_rich_badPk_le querySid?
  resp_pKeys_inj resp_tag_inj richEvalSlot richInv_empty)

/-! ## §1. Factor-of-1 Abort-on-Bad Lemma & Early-Abort Rich Simulator -/

/-- If aborting `out` to a uniform coin whenever `bad` holds yields `boolBias = 0`, then
`𝒟[mx >>= out].boolBias ≤ Pr[bad]` (exact factor `1`, no factor `2` loss). -/
theorem boolBias_le_pr_bad_of_aborted_zero {α : Type} (mx : ProbComp α)
    (bad : α → Bool) (out : α → ProbComp Bool)
    (hZero : 𝒟[mx >>= fun a => if bad a then $ᵗ Bool else out a].boolBias = 0) :
    𝒟[mx >>= out].boolBias ≤ 𝒟[mx >>= fun a => pure (bad a)] {true} := by
  set μ := 𝒟[mx >>= out]
  set ν := 𝒟[mx >>= fun a => if bad a then $ᵗ Bool else out a]
  have hNuHalf : ν {true} = 1 / 2 := by
    rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure ν] at hZero
    have hAbs : ENNReal.absDiff (ν {true}) (1 / 2) = 0 := by
      rcases mul_eq_zero.mp hZero with h2 | hA
      · exact absurd h2 (by simp)
      · exact hA
    unfold ENNReal.absDiff at hAbs
    obtain ⟨h1, h2⟩ := add_eq_zero.mp hAbs
    exact le_antisymm (tsub_eq_zero_iff_le.mp h1) (tsub_eq_zero_iff_le.mp h2)
  have hTwoHalf : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hOneEq : (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := by
    rw [← two_mul, hTwoHalf]
  have hWpHalf : wp mx (fun a => (1 / 2 : ℝ≥0∞) * (if bad a then 1 else 0)) =
      (1 / 2 : ℝ≥0∞) * 𝒟[mx >>= fun a => pure (bad a)] {true} := by
    rw [evalDist_bind_true_eq_wp]
    have hEq : (fun a => (1 / 2 : ℝ≥0∞) * (if bad a then 1 else 0)) =
        (fun a => 𝒟[(pure (bad a) : ProbComp Bool)] {true} * (1 / 2 : ℝ≥0∞)) := by
      funext a; rw [evalDist_pure_true_eq_ite, mul_comm]
    rw [hEq, OracleComp.ProgramLogic.wp_const_mul, mul_comm]
  have hUpper : μ {true} ≤ 1 / 2 + (1 / 2) * 𝒟[mx >>= fun a => pure (bad a)] {true} := by
    nth_rw 1 [← hNuHalf]
    rw [← hWpHalf]
    simp only [μ, ν, evalDist_bind_true_eq_wp, ← wp_add]
    refine wp_mono mx fun a => ?_
    cases bad a with
    | false => simp
    | true =>
        simp only [↓reduceIte, mul_one]
        have hCoin : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 := by simp
        rw [hCoin, ← hOneEq]
        exact MeasureTheory.measure_le_one _ _
  have hLower : 1 / 2 ≤ μ {true} + (1 / 2) * 𝒟[mx >>= fun a => pure (bad a)] {true} := by
    nth_rw 1 [← hNuHalf]
    rw [← hWpHalf]
    simp only [μ, ν, evalDist_bind_true_eq_wp, ← wp_add]
    refine wp_mono mx fun a => ?_
    cases bad a with
    | false => simp
    | true =>
        simp only [↓reduceIte, mul_one]
        have hCoin : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 := by simp
        rw [hCoin]; exact le_add_self
  have hDiff : ENNReal.absDiff (μ {true}) (1 / 2) ≤
      (1 / 2) * 𝒟[mx >>= fun a => pure (bad a)] {true} := by
    unfold ENNReal.absDiff
    rcases le_total (μ {true}) (1 / 2) with hLe | hGe
    · rw [tsub_eq_zero_of_le hLe, zero_add]
      exact tsub_le_iff_left.mpr (by simpa only [add_comm] using hLower)
    · rw [tsub_eq_zero_of_le hGe, add_zero]
      exact tsub_le_iff_left.mpr (by simpa only [add_comm] using hUpper)
  rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure μ]
  calc 2 * ENNReal.absDiff (μ {true}) (1 / 2)
      ≤ 2 * ((1 / 2) * 𝒟[mx >>= fun a => pure (bad a)] {true}) := mul_le_mul' le_rfl hDiff
    _ = 𝒟[mx >>= fun a => pure (bad a)] {true} := by
        rw [← mul_assoc, hTwoHalf, one_mul]

theorem pr_or_le_add {α : Type} (mx : ProbComp α) (p q : α → Bool) :
    𝒟[mx >>= fun a => pure (p a || q a)] {true} ≤
      𝒟[mx >>= fun a => pure (p a)] {true} + 𝒟[mx >>= fun a => pure (q a)] {true} := by
  simp only [evalDist_bind_true_eq_wp, ← wp_add]
  refine wp_mono mx fun a => ?_
  simp only [evalDist_pure_true_eq_ite]
  cases p a <;> cases q a <;> simp

/-- Outcome (`Option Bool`, where `none` means bad event or unclean) of `activePrfRichImpl` for
fixed `secb`. -/
@[expose] def richOutcome {S : Setup} (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S) (secb : Bool) :
    ProbComp (Option Bool) := do
  let (b', finalSt, finalMeta) ←
    (simulateQ (activePrfRichImpl P (activeMSend S b) roMode allowRevealDh) A.run).run
      (ActiveCoreState.empty S secb, Hop4Meta.empty S)
  if finalMeta.badPk || finalMeta.badDh2 || !activeAllTestedClean hybridCheck finalSt then
    pure none
  else
    pure (some b')

/-- Early-abort rich simulator returning `none` as soon as `isDeadRich` becomes `true`. -/
@[expose] def simAbortRich {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh hybridCheck : Bool) :
    OracleComp (unifSpec + keyIndSpec S) Bool → ActiveCoreState S → Hop4Meta S →
    ProbComp (Option Bool)
  | .pure b', st, m =>
      if isDeadRich st m || !activeAllTestedClean hybridCheck st then pure none
      else pure (some b')
  | .queryBind q k, st, m =>
      match q with
      | .inl u =>
          (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v =>
            simAbortRich P M_send roMode allowRevealDh hybridCheck (k v) st m
      | .inr kq =>
          (activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>= fun ((r, st'), m') =>
            if isDeadRich st' m' then pure none
            else simAbortRich P M_send roMode allowRevealDh hybridCheck (k r) st' m'

theorem evalDistEq_simulateQ_eq_simAbortRich {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (st : ActiveCoreState S) (m : Hop4Meta S)
    (hInv : RichInv P M_send st m) :
    ((simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) oa).run (st, m) >>=
      fun (b', finalSt, finalMeta) =>
        if finalMeta.badPk || finalMeta.badDh2 || !activeAllTestedClean hybridCheck finalSt then
          pure none
        else pure (some b')) =ᵈ
      (if isDeadRich st m then pure none
       else simAbortRich P M_send roMode allowRevealDh hybridCheck oa st m) := by
  induction oa using OracleComp.inductionOn generalizing st m with
  | pure b' =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      cases hD : isDeadRich st m with
      | true =>
          simp only [↓reduceIte]
          rcases isDeadRich_imp_bad_or_unclean hP hInv hybridCheck hD with h1 | h2 | h3
          · simp [h1]
          · simp [h2]
          · simp [h3]
      | false =>
          have hNoPk : m.badPk = false := by
            unfold isDeadRich at hD; cases h : m.badPk <;> simp [h] at hD ⊢
          have hNoDh2 : m.badDh2 = false := by
            unfold isDeadRich at hD; cases h : m.badDh2 <;> simp [h] at hD ⊢
          change (if m.badPk || m.badDh2 || !activeAllTestedClean hybridCheck st then pure none
            else pure (some b')) =ᵈ
            (if isDeadRich st m || !activeAllTestedClean hybridCheck st then pure none
             else pure (some b'))
          simp [hNoPk, hNoDh2, hD]
  | query_bind q k ih =>
      rcases q with u | kq
      · simp only [simulateQ_query_bind, StateT.run_bind, bind_assoc]
        change (liftM (OracleSpec.query (spec := unifSpec) u) >>= fun v =>
            (simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) (k v)).run (st, m) >>=
              fun (b', finalSt, finalMeta) =>
                if finalMeta.badPk || finalMeta.badDh2 || !activeAllTestedClean hybridCheck finalSt then
                  pure none
                else pure (some b')) =ᵈ
          (if isDeadRich st m then pure none
           else liftM (OracleSpec.query (spec := unifSpec) u) >>= fun v =>
             simAbortRich P M_send roMode allowRevealDh hybridCheck (k v) st m)
        cases hD : isDeadRich st m with
        | true =>
            simp only [↓reduceIte]
            refine (evalDistEq_bind_right_of_mem_support _ fun v _ => by
              simpa only [hD, ↓reduceIte] using ih v st m hInv).trans (evalDistEq_bind_const _ _)
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact evalDistEq_bind_right_of_mem_support _ fun v _ => by
              simpa only [hD, Bool.false_eq_true, ↓reduceIte] using ih v st m hInv
      · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
          monadLift_self, StateT.run_bind, bind_assoc]
        have hStepRun : (activePrfRichImpl P M_send roMode allowRevealDh (Sum.inr kq)).run (st, m) =
            ((activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>=
              fun ((r, st'), m') => pure (r, (st', m'))) := rfl
        rw [hStepRun]
        simp only [bind_assoc, pure_bind]
        change ((activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>=
            fun ((r, st'), m') =>
              (simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) (k r)).run (st', m') >>=
                fun (b', finalSt, finalMeta) =>
                  if finalMeta.badPk || finalMeta.badDh2 || !activeAllTestedClean hybridCheck finalSt then
                    pure none
                  else pure (some b')) =ᵈ
          (if isDeadRich st m then pure none
           else (activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>=
             fun ((r, st'), m') =>
               if isDeadRich st' m' then pure none
               else simAbortRich P M_send roMode allowRevealDh hybridCheck (k r) st' m')
        cases hD : isDeadRich st m with
        | true =>
            simp only [↓reduceIte]
            refine (evalDistEq_bind_right_of_mem_support _ fun ((r, st'), m') hp => ?_).trans
              (evalDistEq_bind_const _ _)
            have hInv' := activePrfRichStep_preserves_richInv hP roMode allowRevealDh kq st m hInv _ hp
            have hD' := isDeadRich_mono hP roMode allowRevealDh kq st m hInv _ hp hD
            simpa only [hD', ↓reduceIte] using ih r st' m' hInv'
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine evalDistEq_bind_right_of_mem_support _ fun ((r, st'), m') hp => ?_
            have hInv' := activePrfRichStep_preserves_richInv hP roMode allowRevealDh kq st m hInv _ hp
            exact ih r st' m' hInv'

theorem evalDistEq_richOutcome_eq_simAbortRich {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (A : KeyIndAdversary S) (secb : Bool) :
    richOutcome P b roMode allowRevealDh hybridCheck A secb =ᵈ
      simAbortRich P (activeMSend S b) roMode allowRevealDh hybridCheck A.run
        (ActiveCoreState.empty S secb) (Hop4Meta.empty S) := by
  simpa [richOutcome, isDeadRich_empty] using
    evalDistEq_simulateQ_eq_simAbortRich hP roMode allowRevealDh hybridCheck A.run
      (ActiveCoreState.empty S secb) (Hop4Meta.empty S) (richInv_empty P (activeMSend S b) secb)

/-! ## §2. Deferred `secb`-Independent State, `fill`, and Single-Step Commutation -/

/-- Totalized association-list lookup returning `default` on missing keys. -/
@[expose] def lookupKey {α : Type} [BEq α] (m : List (α × DRKey)) (k : α) : DRKey :=
  ((m.find? fun p => p.1 == k).map Prod.snd).getD default

private theorem support_sampleDRKey96_nonempty : (support sampleDRKey96).Nonempty := by
  have hB : word256ToBytes 0 ∈ support sampleBytes32 := by
    unfold sampleBytes32; rw [support_map]; exact ⟨0, by simp, rfl⟩
  refine ⟨⟨word256ToBytes 0, word256ToBytes 0, word256ToBytes 0⟩, ?_⟩
  unfold sampleDRKey96
  simp only [mem_support_bind_iff, mem_support_pure_iff]
  exact ⟨_, hB, _, hB, _, hB, rfl⟩

private theorem support_fillList_nonempty {α : Type} [BEq α]
    (known : List (α × DRKey)) (keys : List α) :
    (support (fillList known keys)).Nonempty := by
  induction keys with
  | nil => exact ⟨[], by simp [fillList]⟩
  | cons x xs ih =>
      rcases ih with ⟨rest, hRest⟩
      unfold fillList
      cases hK : known.find? fun p => p.1 == x with
      | some p =>
          exact ⟨(x, p.2) :: rest, by
            simp only [mem_support_bind_iff, mem_support_pure_iff]
            exact ⟨rest, hRest, rfl⟩⟩
      | none =>
          rcases support_sampleDRKey96_nonempty with ⟨dk, hdk⟩
          exact ⟨(x, dk) :: rest, by
            simp only [mem_support_bind_iff, mem_support_pure_iff]
            exact ⟨rest, hRest, dk, hdk, rfl⟩⟩

private theorem lookupKey_of_find?_some {α : Type} [BEq α]
    {m : List (α × DRKey)} {k : α} {dk : DRKey}
    (h : m.find? (fun p => p.1 == k) = some (k, dk)) :
    lookupKey m k = dk := by
  unfold lookupKey; rw [h]; rfl

private theorem lookupKey_cons_self {α : Type} [BEq α] [LawfulBEq α]
    (m : List (α × DRKey)) (k : α) (dk : DRKey) :
    lookupKey ((k, dk) :: m) k = dk := by
  unfold lookupKey; simp

private theorem lookupKey_cons_ne {α : Type} [BEq α] [LawfulBEq α]
    (m : List (α × DRKey)) {k k' : α} (dk : DRKey) (hne : k' ≠ k) :
    lookupKey ((k', dk) :: m) k = lookupKey m k := by
  unfold lookupKey; simp [beq_false_of_ne hne]

private theorem activeFindPrfCache_of_map {prfMap : List (ActiveTag × DRKey)} (t : ActiveTag) :
    activeFindPrfCache (prfMap.map fun p => (p.1.1, (p.1.2, p.2))) t.1.1 t.1.2 t.2 =
      (prfMap.find? fun p => p.1 == t).map Prod.snd := by
  unfold activeFindPrfCache
  induction prfMap with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨⟨⟨b, s⟩, d⟩, dk⟩
      rcases t with ⟨⟨b0, s0⟩, d0⟩
      simp only [List.map_cons, List.find?_cons]
      have hCond : (((b, s) == (b0, s0)) && (d == d0)) = (((b, s), d) == ((b0, s0), d0)) := by
        cases h1 : ((b, s) == (b0, s0)) <;> cases h2 : (d == d0) <;>
          simp [beq_iff_eq] at h1 h2 ⊢ <;> tauto
      rw [hCond]
      cases (((b, s), d) == ((b0, s0), d0))
      · exact ih
      · rfl

private theorem activeFindPrfCache_of_fillList_mem {known : List (ActiveTag × DRKey)}
    {keys : List ActiveTag} {prfMap : List (ActiveTag × DRKey)}
    (hm : prfMap ∈ support (fillList known keys)) {t : ActiveTag} (ht : t ∈ keys) :
    activeFindPrfCache (prfMap.map fun p => (p.1.1, (p.1.2, p.2))) t.1.1 t.1.2 t.2 =
      some (lookupKey prfMap t) := by
  obtain ⟨dk, hF⟩ := fillList_find?_isSome_of_mem hm ht
  rw [activeFindPrfCache_of_map, hF, lookupKey_of_find?_some hF]; rfl

private theorem activeFindPrfCache_of_fillList_not_mem {known : List (ActiveTag × DRKey)}
    {keys : List ActiveTag} {prfMap : List (ActiveTag × DRKey)}
    (hm : prfMap ∈ support (fillList known keys)) {t : ActiveTag} (ht : t ∉ keys) :
    activeFindPrfCache (prfMap.map fun p => (p.1.1, (p.1.2, p.2))) t.1.1 t.1.2 t.2 = none := by
  rw [activeFindPrfCache_of_map, fillList_find?_eq_none_of_not_mem hm ht]; rfl

/-- `secb`-independent deferred state wrapping `(stBase, meta)` with lazy key lists and explicit
leaked / tested key tables. -/
structure ActiveDefState (S : Setup) where
  stBase        : ActiveCoreState S
  hmeta         : Hop4Meta S
  prfTags       : List ActiveTag
  randKeys      : List ActivePKeys
  knownLeak     : List (ActiveTag × DRKey)
  knownTestReal : List (ActiveTag × DRKey)
  knownTestRand : List (ActivePKeys × DRKey)

@[expose] def ActiveDefState.empty (S : Setup) : ActiveDefState S where
  stBase        := ActiveCoreState.empty S false
  hmeta         := Hop4Meta.empty S
  prfTags       := []
  randKeys      := []
  knownLeak     := []
  knownTestReal := []
  knownTestRand := []

@[expose] def assembleInit {S : Setup} (m : Hop4Meta S)
    (prfMap : List (ActiveTag × DRKey)) (randMap : List (ActivePKeys × DRKey))
    (s : ActiveInitSess S) : ActiveInitSess S :=
  { s with
    drKeyReal := match m.findInitTag s.sid with
      | some t => lookupKey prfMap t
      | none => s.drKeyReal,
    drKeyRand := lookupKey randMap s.pKeys }

@[expose] def assembleResp {S : Setup} (m : Hop4Meta S)
    (prfMap : List (ActiveTag × DRKey)) (randMap : List (ActivePKeys × DRKey))
    (r : ActiveRespSess S) : ActiveRespSess S :=
  { r with
    drKeyReal := match m.findRespTag r.sid with
      | some t => lookupKey prfMap t
      | none => r.drKeyReal,
    drKeyRand := lookupKey randMap r.pKeys }

@[expose] def assembleState {S : Setup} (secb : Bool)
    (prfMap : List (ActiveTag × DRKey)) (randMap : List (ActivePKeys × DRKey))
    (dst : ActiveDefState S) : ActiveCoreState S × Hop4Meta S :=
  ({ dst.stBase with
     secb := secb,
     sessions := dst.stBase.sessions.map (assembleInit dst.hmeta prfMap randMap),
     respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta prfMap randMap),
     prfCache := prfMap.map fun p => (p.1.1, (p.1.2, p.2)) },
   dst.hmeta)

@[expose] def prfKnown {S : Setup} (secb : Bool) (dst : ActiveDefState S) :
    List (ActiveTag × DRKey) :=
  if secb then dst.knownLeak ++ dst.knownTestReal else dst.knownLeak

@[expose] def randKnown {S : Setup} (secb : Bool) (dst : ActiveDefState S) :
    List (ActivePKeys × DRKey) :=
  if secb then [] else dst.knownTestRand

/-- Materializes `(ActiveCoreState S, Hop4Meta S)` for challenge bit `secb` from `secb`-independent
`dst : ActiveDefState S`. -/
@[expose] def fill {S : Setup} (secb : Bool) (dst : ActiveDefState S) :
    ProbComp (ActiveCoreState S × Hop4Meta S) := do
  let prfMap ← fillList (prfKnown secb dst) dst.prfTags
  let randMap ← fillList (randKnown secb dst) dst.randKeys
  pure (assembleState secb prfMap randMap dst)

private theorem support_fill_nonempty {S : Setup} (secb : Bool) (dst : ActiveDefState S) :
    (support (fill secb dst)).Nonempty := by
  obtain ⟨pm, hpm⟩ := support_fillList_nonempty (prfKnown secb dst) dst.prfTags
  obtain ⟨rm, hrm⟩ := support_fillList_nonempty (randKnown secb dst) dst.randKeys
  exact ⟨assembleState secb pm rm dst, by
    unfold fill; simp only [mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨pm, hpm, rm, hrm, rfl⟩⟩

private theorem isDeadRich_assembleState {S : Setup} (secb : Bool)
    (prfMap : List (ActiveTag × DRKey)) (randMap : List (ActivePKeys × DRKey))
    (dst : ActiveDefState S) :
    isDeadRich (assembleState secb prfMap randMap dst).1 (assembleState secb prfMap randMap dst).2 =
      isDeadRich dst.stBase dst.hmeta := by
  simp only [isDeadRich, assembleState, List.any_map, Function.comp_def, assembleInit, assembleResp]

private theorem activeAllTestedCleanMode_assembleState {S : Setup} (useRo secb : Bool)
    (prfMap : List (ActiveTag × DRKey)) (randMap : List (ActivePKeys × DRKey))
    (dst : ActiveDefState S) :
    activeAllTestedCleanMode useRo (assembleState secb prfMap randMap dst).1 =
      activeAllTestedCleanMode useRo dst.stBase := by
  simp only [activeAllTestedCleanMode, assembleState, List.any_map, Function.comp_def, assembleInit,
    assembleResp]
  rfl

private theorem activeAllTestedClean_assembleState {S : Setup} (hybridCheck secb : Bool)
    (prfMap : List (ActiveTag × DRKey)) (randMap : List (ActivePKeys × DRKey))
    (dst : ActiveDefState S) :
    activeAllTestedClean hybridCheck (assembleState secb prfMap randMap dst).1 =
      activeAllTestedClean hybridCheck dst.stBase := by
  unfold activeAllTestedClean
  cases hybridCheck <;> simp [activeAllTestedCleanMode_assembleState]

/-- `RichInv` on `assembleState` depends ONLY on `dst.stBase`, `dst.hmeta`, and `prfMap.map Prod.fst = dst.prfTags`. -/
private theorem richInv_assembleState_of_same_keys {S : Setup} {P : Primitives} {M_send : Nat}
    {dst : ActiveDefState S} {secb₁ secb₂ : Bool}
    {pm₁ pm₂ : List (ActiveTag × DRKey)} {rm₁ rm₂ : List (ActivePKeys × DRKey)}
    (hNd : dst.prfTags.Nodup)
    (_hK₁ : pm₁.map Prod.fst = dst.prfTags) (hK₂ : pm₂.map Prod.fst = dst.prfTags)
    (hInitIn : ∀ s ∈ dst.stBase.sessions, ∀ t, dst.hmeta.findInitTag s.sid = some t → t ∈ dst.prfTags)
    (hRespIn : ∀ r ∈ dst.stBase.respSessions, ∀ t, dst.hmeta.findRespTag r.sid = some t → t ∈ dst.prfTags)
    (hRich : RichInv P M_send (assembleState secb₁ pm₁ rm₁ dst).1 dst.hmeta) :
    RichInv P M_send (assembleState secb₂ pm₂ rm₂ dst).1 dst.hmeta := by
  have hMapI : ∀ pm rm, (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).map (·.sid) =
      dst.stBase.sessions.map (·.sid) := fun pm rm => by
    rw [List.map_map]; rfl
  have hMapR : ∀ pm rm, (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).map (·.sid) =
      dst.stBase.respSessions.map (·.sid) := fun pm rm => by
    rw [List.map_map]; rfl
  have hFindPm₂ : ∀ {t}, t ∈ dst.prfTags →
      activeFindPrfCache (pm₂.map fun p => (p.1.1, (p.1.2, p.2))) t.1.1 t.1.2 t.2 =
        some (lookupKey pm₂ t) := by
    intro t ht
    have hM : t ∈ pm₂.map Prod.fst := hK₂.symm ▸ ht
    rcases List.mem_map.mp hM with ⟨⟨t', dk⟩, hMem, rfl⟩
    have hF := find?_eq_some_of_mem_map_nodup (hK₂.symm ▸ hNd : (pm₂.map Prod.fst).Nodup) hMem
    rw [activeFindPrfCache_of_map, hF, lookupKey_of_find?_some hF]; rfl
  have hCacheMap : (pm₂.map fun p => (p.1.1, (p.1.2, p.2))).map (fun e => (e.1, e.2.1)) = dst.prfTags := by
    rw [List.map_map]; exact hK₂
  refine {
    prinsNodup := hRich.prinsNodup,
    prinsWf := hRich.prinsWf,
    advWf := hRich.advWf,
    spksNodup := hRich.spksNodup,
    spkCntEq := hRich.spkCntEq,
    spksWf := hRich.spksWf,
    spksBIdxNodup := hRich.spksBIdxNodup,
    spksPqPkNodup := hRich.spksPqPkNodup,
    opksNodup := hRich.opksNodup,
    opksWf := hRich.opksWf,
    prfCacheNodup := hCacheMap ▸ hNd,
    initSidNodup := by simpa [assembleState, hMapI] using hRich.initSidNodup,
    initMetaMapSid := by simpa [assembleState, hMapI] using hRich.initMetaMapSid,
    initDh2Nodup := hRich.initDh2Nodup,
    initWf := fun s hs => by
      simp only [assembleState, List.mem_map] at hs
      rcases hs with ⟨s0, hs0, rfl⟩
      have hs1 : assembleInit dst.hmeta pm₁ rm₁ s0 ∈ (assembleState secb₁ pm₁ rm₁ dst).1.sessions :=
        List.mem_map_of_mem hs0
      rcases hRich.initWf _ hs1 with
        ⟨ikASk, ikB, spkB, opkB?, tag?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      refine ⟨ikASk, ikB, spkB, opkB?, tag?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
      intro t ht
      have hOld := h13 t ht
      have hFindTag : dst.hmeta.findInitTag s0.sid = some t := by
        have hEq := hRich.findInitTag_eq hM0
        exact hEq.trans ht
      refine ⟨hOld.1, hOld.2.1, ?_⟩
      simp only [assembleInit, hFindTag]
      exact hFindPm₂ (hInitIn s0 hs0 t hFindTag),
    respSidNodup := by simpa [assembleState, hMapR] using hRich.respSidNodup,
    respMetaMapSid := by simpa [assembleState, hMapR] using hRich.respMetaMapSid,
    respUsed := fun r hr => by
      simp only [assembleState, List.mem_map] at hr
      rcases hr with ⟨r0, hr0, rfl⟩
      exact hRich.respUsed (assembleResp dst.hmeta pm₁ rm₁ r0) (List.mem_map_of_mem hr0),
    seenTriplesNodup := hRich.seenTriplesNodup,
    seenTriplesLen := by simpa [assembleState] using hRich.seenTriplesLen,
    respWf := fun i hi => by
      have hi0 : i < dst.stBase.respSessions.length := by simpa [assembleState] using hi
      have hi1 : i < (assembleState secb₁ pm₁ rm₁ dst).1.respSessions.length := by
        simpa [assembleState] using hi0
      rcases hRich.respWf i hi1 with
        ⟨k, j, e, b, ikAPk, opkSk?, tag?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      simp only [assembleState, List.getElem_map] at hM0 hT0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
      refine ⟨k, j, e, b, ikAPk, opkSk?, tag?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
      cases hAF : activeFirstSlot b.revSlots dst.stBase.respSessions[i].pKeys.kemCt with
      | none => simp only [assembleResp, hAF] at h12 ⊢; exact h12
      | some slMin =>
          simp only [assembleResp, hAF] at h12 ⊢
          refine ⟨h12.1, ?_⟩
          have hFindTag : dst.hmeta.findRespTag dst.stBase.respSessions[i].sid =
              some ((b.bIdx, slMin.sIdx), (P.x25519 b.spkSk ikAPk,
                P.x25519 e.secIKA0 dst.stBase.respSessions[i].pKeys.ekAPk,
                P.x25519 b.spkSk dst.stBase.respSessions[i].pKeys.ekAPk,
                opkSk?.map fun sk => P.x25519 sk dst.stBase.respSessions[i].pKeys.ekAPk)) :=
            (hRich.findRespTag_eq hM0).trans h12.1
          rw [hFindTag]
          exact hFindPm₂ (hRespIn dst.stBase.respSessions[i] (List.getElem_mem hi0) _ hFindTag) }

/-- Bookkeeping invariant on `ActiveDefState S` (maintained on every alive state). -/
structure DefInv {S : Setup} (P : Primitives) (M_send : Nat) (dst : ActiveDefState S) : Prop where
  rich : ∀ secb p, p ∈ support (fill secb dst) → RichInv P M_send p.1 p.2
  prfTagsNd : dst.prfTags.Nodup
  randKeysNd : dst.randKeys.Nodup
  initTagsIn : ∀ s ∈ dst.stBase.sessions, ∀ t, dst.hmeta.findInitTag s.sid = some t → t ∈ dst.prfTags
  respTagsIn : ∀ r ∈ dst.stBase.respSessions, ∀ t, dst.hmeta.findRespTag r.sid = some t → t ∈ dst.prfTags
  randKeysMem : ∀ pk, pk ∈ dst.randKeys ↔
    (∃ s ∈ dst.stBase.sessions, s.pKeys = pk) ∨ (∃ r ∈ dst.stBase.respSessions, r.pKeys = pk)
  leakWf : ∀ p ∈ dst.knownLeak, p.1 ∈ dst.prfTags ∧
    ((∃ s ∈ dst.stBase.sessions, dst.hmeta.findInitTag s.sid = some p.1 ∧ (s.revealed = true ∨ s.fresh = false)) ∨
     (∃ r ∈ dst.stBase.respSessions, dst.hmeta.findRespTag r.sid = some p.1 ∧ (r.revealed = true ∨ r.senderHon = false)))
  testRealWf : ∀ p ∈ dst.knownTestReal, p.1 ∈ dst.prfTags ∧
    ((∃ s ∈ dst.stBase.sessions, s.tested = true ∧ dst.hmeta.findInitTag s.sid = some p.1) ∨
     (∃ r ∈ dst.stBase.respSessions, r.tested = true ∧ dst.hmeta.findRespTag r.sid = some p.1))
  testRandWf : ∀ p ∈ dst.knownTestRand,
    (∃ s ∈ dst.stBase.sessions, s.tested = true ∧ s.pKeys = p.1) ∨
    (∃ r ∈ dst.stBase.respSessions, r.tested = true ∧ r.pKeys = p.1)
  testedSync :
    (∀ s ∈ dst.stBase.sessions, s.tested = true →
      ∃ t dk, dst.hmeta.findInitTag s.sid = some t ∧
        dst.knownTestReal.find? (fun p => p.1 == t) = some (t, dk) ∧
        dst.knownTestRand.find? (fun p => p.1 == s.pKeys) = some (s.pKeys, dk)) ∧
    (∀ r ∈ dst.stBase.respSessions, r.tested = true →
      ∃ t dk, dst.hmeta.findRespTag r.sid = some t ∧
        dst.knownTestReal.find? (fun p => p.1 == t) = some (t, dk) ∧
        dst.knownTestRand.find? (fun p => p.1 == r.pKeys) = some (r.pKeys, dk))

theorem defInv_empty {S : Setup} (P : Primitives) (M_send : Nat) :
    DefInv P M_send (ActiveDefState.empty S) :=
  { rich := fun secb p hp => by
      simp only [fill, ActiveDefState.empty, fillList, pure_bind, mem_support_pure_iff] at hp
      subst hp; exact richInv_empty P M_send secb,
    prfTagsNd := List.nodup_nil,
    randKeysNd := List.nodup_nil,
    initTagsIn := fun _ h => absurd h List.not_mem_nil,
    respTagsIn := fun _ h => absurd h List.not_mem_nil,
    randKeysMem := fun _ => by simp [ActiveDefState.empty, ActiveCoreState.empty],
    leakWf := fun _ h => absurd h List.not_mem_nil,
    testRealWf := fun _ h => absurd h List.not_mem_nil,
    testRandWf := fun _ h => absurd h List.not_mem_nil,
    testedSync := ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩ }

/-- Extracts a `RichInv` witness for `dst.stBase` (via arbitrary `fill` element) to apply
`ActiveHops4Base` algebraic lemmas directly on `dst.stBase` and `dst.hmeta`. -/
private theorem DefInv.baseRich {S : Setup} {P : Primitives} {M_send : Nat}
    {dst : ActiveDefState S} (hInv : DefInv P M_send dst) :
    ∃ pm rm, pm ∈ support (fillList (prfKnown false dst) dst.prfTags) ∧
      rm ∈ support (fillList (randKnown false dst) dst.randKeys) ∧
      RichInv P M_send (assembleState false pm rm dst).1 dst.hmeta := by
  obtain ⟨pm, hpm⟩ := support_fillList_nonempty (prfKnown false dst) dst.prfTags
  obtain ⟨rm, hrm⟩ := support_fillList_nonempty (randKnown false dst) dst.randKeys
  have hMem : assembleState false pm rm dst ∈ support (fill false dst) := by
    unfold fill; simp only [mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨pm, hpm, rm, hrm, rfl⟩
  exact ⟨pm, rm, hpm, hrm, hInv.rich false _ hMem⟩

/-- When `isDeadRich dst.stBase dst.hmeta = false`, `knownLeak` and `knownTestReal` have disjoint keys. -/
private theorem DefInv.leak_testReal_disjoint {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) {dst : ActiveDefState S}
    (hInv : DefInv P M_send dst) (hAlive : isDeadRich dst.stBase dst.hmeta = false)
    {t : ActiveTag} :
    (dst.knownLeak.find? fun p => p.1 == t).isSome = true →
    dst.knownTestReal.find? (fun p => p.1 == t) = none := by
  intro hL
  cases hFL : dst.knownLeak.find? fun p => p.1 == t with
  | none => simp [hFL] at hL
  | some pL =>
      cases hFT : dst.knownTestReal.find? fun p => p.1 == t with
      | none => rfl
      | some pT =>
          exfalso
          have hLEq : pL.1 = t := by have h := List.find?_some hFL; exact beq_iff_eq.mp h
          have hTEq : pT.1 = t := by have h := List.find?_some hFT; exact beq_iff_eq.mp h
          have hLInfo := (hInv.leakWf pL (List.mem_of_find?_eq_some hFL)).2
          have hTInfo := (hInv.testRealWf pT (List.mem_of_find?_eq_some hFT)).2
          rw [hLEq] at hLInfo; rw [hTEq] at hTInfo
          obtain ⟨pm, rm, _, _, hR⟩ := hInv.baseRich
          have hNoDh2 : dst.hmeta.badDh2 = false := by
            unfold isDeadRich at hAlive; cases h : dst.hmeta.badDh2 <;> simp [h] at hAlive ⊢
          have hAlive' := isDeadRich_assembleState false pm rm dst ▸ hAlive
          unfold isDeadRich at hAlive'
          simp only [Bool.or_eq_false_iff, List.any_eq_false] at hAlive'
          rcases hLInfo with ⟨sL, hsL, hTagSL, hBadSL⟩ | ⟨rL, hrL, hTagRL, hBadRL⟩
          · rcases hTInfo with ⟨sT, hsT, hTestST, hTagST⟩ | ⟨rT, hrT, hTestRT, hTagRT⟩
            · have hEq := init_tag_inj hR hNoDh2 (List.mem_map_of_mem hsL) (List.mem_map_of_mem hsT)
                hTagSL hTagST
              have hSBad : (!((sT.fresh && sT.pqspkHon && !sT.revealed)) ||
                  (dst.hmeta.findInitTag sT.sid).isNone ||
                  (assembleState false pm rm dst).1.respSessions.any fun r =>
                    (dst.hmeta.findRespTag r.sid == dst.hmeta.findInitTag sT.sid || sT.pKeys == r.pKeys) &&
                      (r.revealed || !r.senderHon)) = false := by
                have h := hAlive'.1.2 (assembleInit dst.hmeta pm rm sT) (List.mem_map_of_mem hsT)
                simp only [assembleInit, assembleState, hTestST, Bool.true_and, Bool.not_eq_true] at h
                exact h
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false',
                Bool.and_eq_true, Bool.not_eq_true'] at hSBad
              have hFr : sL.fresh = true := by
                have := congrArg ActiveInitSess.fresh hEq; dsimp [assembleInit] at this
                rw [this]; exact hSBad.1.1.1.1
              have hRev : sL.revealed = false := by
                have := congrArg ActiveInitSess.revealed hEq; dsimp [assembleInit] at this
                rw [this]; exact hSBad.1.1.2
              rcases hBadSL with h1 | h2
              · simp [hRev] at h1
              · simp [hFr] at h2
            · have hRBad : (!(!rT.revealed && rT.senderHon) || (dst.hmeta.findRespTag rT.sid).isNone ||
                  (assembleState false pm rm dst).1.sessions.any fun s =>
                    (dst.hmeta.findInitTag s.sid == dst.hmeta.findRespTag rT.sid || s.pKeys == rT.pKeys) &&
                      (s.revealed || !s.fresh || !s.pqspkHon)) = false := by
                have h := hAlive'.2 (assembleResp dst.hmeta pm rm rT) (List.mem_map_of_mem hrT)
                simp only [assembleResp, assembleState, hTestRT, Bool.true_and, Bool.not_eq_true] at h
                exact h
              simp only [Bool.or_eq_false_iff, List.any_eq_false] at hRBad
              have hKill := hRBad.2 (assembleInit dst.hmeta pm rm sL) (List.mem_map_of_mem hsL)
              simp only [assembleInit, hTagSL, hTagRT, beq_self_eq_true, Bool.true_or,
                Bool.true_and, Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hKill
              rcases hBadSL with h1 | h2
              · simp [hKill] at h1
              · simp [hKill] at h2
          · rcases hTInfo with ⟨sT, hsT, hTestST, hTagST⟩ | ⟨rT, hrT, hTestRT, hTagRT⟩
            · have hSBad : (!((sT.fresh && sT.pqspkHon && !sT.revealed)) ||
                  (dst.hmeta.findInitTag sT.sid).isNone ||
                  (assembleState false pm rm dst).1.respSessions.any fun r =>
                    (dst.hmeta.findRespTag r.sid == dst.hmeta.findInitTag sT.sid || sT.pKeys == r.pKeys) &&
                      (r.revealed || !r.senderHon)) = false := by
                have h := hAlive'.1.2 (assembleInit dst.hmeta pm rm sT) (List.mem_map_of_mem hsT)
                simp only [assembleInit, assembleState, hTestST, Bool.true_and, Bool.not_eq_true] at h
                exact h
              simp only [Bool.or_eq_false_iff, List.any_eq_false] at hSBad
              have hKill := hSBad.2 (assembleResp dst.hmeta pm rm rL) (List.mem_map_of_mem hrL)
              simp only [assembleResp, hTagRL, hTagST, beq_self_eq_true, Bool.true_or,
                Bool.true_and, Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hKill
              rcases hBadRL with h1 | h2
              · simp [hKill] at h1
              · simp [hKill] at h2
            · have hEq := resp_tag_inj hP hR (List.mem_map_of_mem hrL) (List.mem_map_of_mem hrT)
                hTagRL hTagRT
              have hRBad : (!(!rT.revealed && rT.senderHon) || (dst.hmeta.findRespTag rT.sid).isNone ||
                  (assembleState false pm rm dst).1.sessions.any fun s =>
                    (dst.hmeta.findInitTag s.sid == dst.hmeta.findRespTag rT.sid || s.pKeys == rT.pKeys) &&
                      (s.revealed || !s.fresh || !s.pqspkHon)) = false := by
                have h := hAlive'.2 (assembleResp dst.hmeta pm rm rT) (List.mem_map_of_mem hrT)
                simp only [assembleResp, assembleState, hTestRT, Bool.true_and, Bool.not_eq_true] at h
                exact h
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false',
                Bool.and_eq_true, Bool.not_eq_true'] at hRBad
              have hSH : rL.senderHon = true := by
                have := congrArg ActiveRespSess.senderHon hEq; dsimp [assembleResp] at this
                rw [this]; exact hRBad.1.1.2
              have hRev : rL.revealed = false := by
                have := congrArg ActiveRespSess.revealed hEq; dsimp [assembleResp] at this
                rw [this]; exact hRBad.1.1.1
              rcases hBadRL with h1 | h2
              · simp [hRev] at h1
              · simp [hSH] at h2

private theorem find?_append_eq_of_left_none {α : Type} {l₁ l₂ : List α} {p : α → Bool}
    (h : l₁.find? p = none) : (l₁ ++ l₂).find? p = l₂.find? p := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.find?_cons] at h
      cases hpx : p x with
      | true => simp [hpx] at h
      | false => simp only [hpx] at h; simp [List.cons_append, hpx, ih h]

private theorem find?_append_eq_of_left_some {α : Type} {l₁ l₂ : List α} {p : α → Bool} {a : α}
    (h : l₁.find? p = some a) : (l₁ ++ l₂).find? p = some a := by
  induction l₁ with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.find?_cons] at h
      cases hpx : p x with
      | true => simp only [hpx] at h; simp [List.cons_append, hpx, h]
      | false => simp only [hpx] at h; simp [List.cons_append, hpx, ih h]

/-- Single `secb`-independent deferred step matching `activePrfRichStep` on alive transitions. -/
@[expose] def activeDefStep {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (q : KeyIndQuery S) (dst : ActiveDefState S) :
    ProbComp (KeyIndResponse × ActiveDefState S) :=
  let st := dst.stBase
  let m := dst.hmeta
  let defInit : Bool → SessionId S → Fin S.N_id → PreKeyBundleInput →
      ProbComp (KeyIndResponse × ActiveDefState S) := fun isOpk sid u bu => do
    let opkModeOk := if isOpk then bu.opkB?.isSome else bu.opkB?.isNone
    let lenOk :=
      (bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == SignalPqxdh.kyberPkLen) &&
      bu.opkB?.elim true (fun p => p.2.length == 32)
    if !(opkModeOk && lenOk && !(st.sessions.any fun s => s.sid == sid)) then
      return (.noneResp, dst)
    let some (_, uEntry) := st.principals.find? fun p => p.1 == u.val | return (.noneResp, dst)
    let ikBP8 := P.pow8 bu.ikB
    let spkBP8 := P.pow8 bu.spkB
    let opkBP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk
    if !activeKoskBundleOk st.principals st.spkBundles st.opkEntries st.advKeysP8 ikBP8 spkBP8 opkBP8? then
      return (.noneResp, dst)
    let sigPkB := activeResolveSigPk st.principals bu.ikB ikBP8
    if !(P.sigVerify sigPkB (SignalPqxdh.encodeEC bu.spkB) bu.spkSig &&
         P.sigVerify sigPkB (SignalPqxdh.encodeKEM bu.pqspkB) bu.pqspkSig) then
      return (.noneResp, dst)
    let ekASk ← sampleBytes32
    let ekAPk := P.x25519Base ekASk
    let dh1 := P.x25519 uEntry.secIKA0 bu.spkB
    let dh2 := P.x25519 ekASk bu.ikB
    let dh3 := P.x25519 ekASk bu.spkB
    let dh4? := bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk
    let dupDh2 := m.initMeta.any fun p => p.2.1 == dh2
    let fresh := activeIsHonestUncorrupted st.principals ikBP8
    let (spkHon, opkHon, pqspkHon) :=
      activeCheckBundleProv st.principals st.spkBundles st.opkEntries ikBP8 spkBP8 opkBP8? bu.pqspkB
    match st.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
    | none =>
        let coins ← sampleBytes32
        match P.kemEncaps bu.pqspkB coins with
        | none => return (.noneResp, dst)
        | some (ss, kemCt) =>
            let detDk := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)
            let pKeys : ActivePKeys :=
              { ikAP8 := uEntry.ikAPkP8, peerIkP8 := ikBP8, peerSpkP8 := spkBP8,
                peerOpkP8? := opkBP8?, ekAPk := ekAPk, peerPqspk := bu.pqspkB, kemCt := kemCt }
            let sess : ActiveInitSess S :=
              { sid, fresh, spkHon, opkHon, pqspkHon, tested := false, revealed := false,
                pKeys, ekASk, drKeyReal := detDk, drKeyRand := default }
            let st' := { st with sessions := sess :: st.sessions, sendCnt := st.sendCnt + 1 }
            let m' := { m with initMeta := (sid, dh2, none) :: m.initMeta, badDh2 := m.badDh2 || dupDh2 }
            let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
            let dst' := { dst with stBase := st', hmeta := m', randKeys := randKeys' }
            let hdr : HandshakeHdr :=
              { ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bu.spkId,
                opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt }
            match activeFindHonestPrin st.principals ikBP8 with
            | none => return (.initUnfreshResp detDk hdr, dst')
            | some _ => return (.hdrResp hdr, dst')
    | some (_, bE) =>
        match bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
        | none => return (.noneResp, dst)
        | some slot =>
            match activeFirstSlot bE.revSlots slot.ct with
            | none => return (.noneResp, dst)
            | some slotMin =>
                let kemCt := slot.ct
                let tag : ActiveTag := ((bE.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
                let pKeys : ActivePKeys :=
                  { ikAP8 := uEntry.ikAPkP8, peerIkP8 := ikBP8, peerSpkP8 := spkBP8,
                    peerOpkP8? := opkBP8?, ekAPk := ekAPk, peerPqspk := bu.pqspkB, kemCt := kemCt }
                let sess : ActiveInitSess S :=
                  { sid, fresh, spkHon, opkHon, pqspkHon, tested := false, revealed := false,
                    pKeys, ekASk, drKeyReal := default, drKeyRand := default }
                let st' := { st with sessions := sess :: st.sessions, sendCnt := st.sendCnt + 1 }
                let m' := { m with initMeta := (sid, dh2, some tag) :: m.initMeta, badDh2 := m.badDh2 || dupDh2 }
                let prfTags' := if dst.prfTags.any (· == tag) then dst.prfTags else tag :: dst.prfTags
                let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
                let hdr : HandshakeHdr :=
                  { ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bu.spkId,
                    opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt }
                match activeFindHonestPrin st.principals ikBP8 with
                | some _ =>
                    return (.hdrResp hdr, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
                | none =>
                    if isDeadRich st' m' then
                      return (.initUnfreshResp default hdr, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
                    else
                      match dst.knownLeak.find? fun p => p.1 == tag with
                      | some (_, dk) =>
                          return (.initUnfreshResp dk hdr, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
                      | none =>
                          let dk ← sampleDRKey96
                          return (.initUnfreshResp dk hdr,
                            { dst with
                              stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys',
                              knownLeak := (tag, dk) :: dst.knownLeak })
  let defAcc : Bool → SessionId S → Fin S.N_id → Fin S.N_recv → Nat → HandshakeHdr →
      ProbComp (KeyIndResponse × ActiveDefState S) := fun isOpk sid k j ol hdr => do
    let opkIdOk := if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none
    let hdrOk := (hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
      opkIdOk && (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32) &&
      (hdr.kemCt.length == SignalPqxdh.kyberCtLen)
    let usedOk :=
      if isOpk then !st.usedRecvOPK.any fun t => t == (k.val, j.val, ol)
      else !st.usedRecvNoOPK.any fun t => t == (k.val, j.val, ol)
    if !(hdrOk && usedOk) then return (.noneResp, dst)
    let ikAP8 := P.pow8 hdr.ikAPk
    if !activeKoskSenderOk st.principals st.advKeysP8 ikAP8 then return (.noneResp, dst)
    let some (_, kEntry) := st.principals.find? fun p => p.1 == k.val | return (.noneResp, dst)
    let some (_, bEntry) := st.spkBundles.find? fun p => p.1 == (k.val, j.val) | return (.noneResp, dst)
    let some oEntry :=
      (if isOpk then
         match st.opkEntries.find? fun p => p.1 == (k.val, j.val, ol) with
         | none => none
         | some (_, o) => if o.consumed then none else some o
       else some ⟨[], [], [], false⟩)
      | return (.noneResp, dst)
    let replayOk := !st.seenTriples.any fun t =>
      t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2
    if !replayOk then return (.noneResp, dst)
    if !P.isCanonical hdr.ekAPk then return (.noneResp, dst)
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let dh4? := if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none
    let z32 := List.replicate 32 (0 : UInt8)
    let dhOk := (dh1 != z32) && (dh2 != z32) && (dh3 != z32) &&
      dh4?.elim true (fun d4 => d4 != z32)
    if !dhOk then return (.noneResp, dst)
    let opkP8? := if isOpk then some oEntry.opkPkP8 else none
    let pKeys : ActivePKeys :=
      { ikAP8 := ikAP8, peerIkP8 := kEntry.ikAPkP8, peerSpkP8 := bEntry.spkPkP8,
        peerOpkP8? := opkP8?, ekAPk := hdr.ekAPk, peerPqspk := bEntry.pqPk, kemCt := hdr.kemCt }
    let senderHon := (activeFindHonestPrin st.principals ikAP8).isSome
    let opks' :=
      if isOpk then
        st.opkEntries.map fun (idx, o) =>
          if idx == (k.val, j.val, ol) then (idx, { o with consumed := true }) else (idx, o)
      else st.opkEntries
    let uOpk' := if isOpk then (k.val, j.val, ol) :: st.usedRecvOPK else st.usedRecvOPK
    let uNoOpk' := if isOpk then st.usedRecvNoOPK else (k.val, j.val, ol) :: st.usedRecvNoOPK
    let triple' := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)
    let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
    match activeFirstSlot bEntry.revSlots hdr.kemCt with
    | none =>
        match P.kemDecaps bEntry.pqSk hdr.kemCt with
        | none => return (.noneResp, dst)
        | some ss =>
            let detDk := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)
            let respEntry : ActiveRespSess S :=
              { sid, senderHon, tested := false, revealed := false, pKeys,
                drKeyReal := detDk, drKeyRand := default }
            let st' := { st with
              opkEntries := opks', respSessions := respEntry :: st.respSessions,
              usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: st.seenTriples,
              recvCnt := st.recvCnt + 1 }
            let m' := { m with respMeta := (sid, none) :: m.respMeta }
            let dst' := { dst with stBase := st', hmeta := m', randKeys := randKeys' }
            return (if senderHon then .acceptFreshResp else .drKeyResp detDk, dst')
    | some slotMin =>
        let tag : ActiveTag := ((bEntry.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
        let respEntry : ActiveRespSess S :=
          { sid, senderHon, tested := false, revealed := false, pKeys,
            drKeyReal := default, drKeyRand := default }
        let st' := { st with
          opkEntries := opks', respSessions := respEntry :: st.respSessions,
          usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: st.seenTriples,
          recvCnt := st.recvCnt + 1 }
        let m' := { m with respMeta := (sid, some tag) :: m.respMeta }
        let prfTags' := if dst.prfTags.any (· == tag) then dst.prfTags else tag :: dst.prfTags
        if senderHon then
          return (.acceptFreshResp, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
        else if isDeadRich st' m' then
          return (.drKeyResp default, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
        else
          match dst.knownLeak.find? fun p => p.1 == tag with
          | some (_, dk) =>
              return (.drKeyResp dk, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
          | none =>
              let dk ← sampleDRKey96
              return (.drKeyResp dk,
                { dst with
                  stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys',
                  knownLeak := (tag, dk) :: dst.knownLeak })
  match q with
  | .initPrin u => do
      if st.principals.any fun p => p.1 == u.val then return (.noneResp, dst)
      let sk ← sampleBytes32
      let ik := P.x25519Base sk
      return (.initPrinResp ik ik, { dst with stBase := { st with principals := (u.val, ⟨sk, ik, P.pow8 ik, false⟩) :: st.principals } })
  | .corruptIK u =>
      match st.principals.find? fun p => p.1 == u.val with
      | none => pure (.noneResp, dst)
      | some (_, hit) =>
          let prins' := st.principals.map fun (idx, e) =>
            if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)
          pure (.corrResp hit.secIKA0 hit.secIKA0, { dst with stBase := { st with principals := prins' } })
  | .genSPK u j => do
      if st.spkBundles.any fun p => p.1 == (u.val, j.val) then return (.noneResp, dst)
      let some (_, uEntry) := st.principals.find? fun p => p.1 == u.val | return (.noneResp, dst)
      let spkSk ← sampleBytes32
      let spkPk := P.x25519Base spkSk
      let rSpk ← sampleRandom64
      let spkSig := P.sigSign uEntry.secIKA0 (SignalPqxdh.encodeEC spkPk) rSpk
      let (pqPk, pqSk) ← sampleKemKeyGen P
      let slots ← genNormalSlotsLean P M_send pqPk
      let dupPk := st.spkBundles.any fun p => p.2.pqPk == pqPk
      let rPq ← sampleRandom64
      let pqSig := P.sigSign uEntry.secIKA0 (SignalPqxdh.encodeKEM pqPk) rPq
      let bEntry : ActiveSpk :=
        { bIdx := st.spkCnt, spkSk, spkPk, spkPkP8 := P.pow8 spkPk, pqSk, pqPk,
          revealed := false, revSlots := slots }
      let buOut : PreKeyBundleInput :=
        { ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig,
          opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqPk, pqspkSig := pqSig }
      return (.bundleResp buOut,
        { dst with
          stBase := { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles, spkCnt := st.spkCnt + 1 },
          hmeta := { m with badPk := m.badPk || dupPk } })
  | .genOPK u j o => do
      if st.opkEntries.any fun p => p.1 == (u.val, j.val, o.val) then return (.noneResp, dst)
      let sk ← sampleBytes32
      let pk := P.x25519Base sk
      return (.pkResp pk,
        { dst with stBase := { st with opkEntries := ((u.val, j.val, o.val), ⟨sk, pk, P.pow8 pk, false⟩) :: st.opkEntries } })
  | .initiateOPK u i bu => defInit true (.sendOPK u i) u bu
  | .initiateNoOPK u i bu => defInit false (.sendNoOPK u i) u bu
  | .acceptOPK k j o hdr => defAcc true (.recvOPK k j o) k j o.val hdr
  | .acceptNoOPK k j l hdr => defAcc false (.recvNoOPK k j l) k j l.val hdr
  | .testSession sid =>
      match st.sessions.find? fun s => s.sid == sid with
      | some e =>
          if e.fresh && !e.tested && !e.revealed then
            let st' := { st with sessions := st.sessions.map fun s =>
              if s.sid == sid then { s with tested := true } else s }
            if isDeadRich st' m then pure (.drKeyResp default, { dst with stBase := st' })
            else
              match m.findInitTag e.sid with
              | none => pure (.drKeyResp default, { dst with stBase := st' })
              | some t =>
                  match dst.knownTestRand.find? fun p => p.1 == e.pKeys with
                  | some (_, dk) => pure (.drKeyResp dk, { dst with stBase := st' })
                  | none => do
                      let dk ← sampleDRKey96
                      pure (.drKeyResp dk,
                        { dst with
                          stBase := st',
                          knownTestReal := (t, dk) :: dst.knownTestReal,
                          knownTestRand := (e.pKeys, dk) :: dst.knownTestRand })
          else pure (.noneResp, dst)
      | none =>
          match st.respSessions.find? fun r => r.sid == sid with
          | none => pure (.noneResp, dst)
          | some r =>
              if r.senderHon && !r.tested && !r.revealed then
                let st' := { st with respSessions := st.respSessions.map fun x =>
                  if x.sid == sid then { x with tested := true } else x }
                if isDeadRich st' m then pure (.drKeyResp default, { dst with stBase := st' })
                else
                  match m.findRespTag r.sid with
                  | none => pure (.drKeyResp default, { dst with stBase := st' })
                  | some t =>
                      match dst.knownTestRand.find? fun p => p.1 == r.pKeys with
                      | some (_, dk) => pure (.drKeyResp dk, { dst with stBase := st' })
                      | none => do
                          let dk ← sampleDRKey96
                          pure (.drKeyResp dk,
                            { dst with
                              stBase := st',
                              knownTestReal := (t, dk) :: dst.knownTestReal,
                              knownTestRand := (r.pKeys, dk) :: dst.knownTestRand })
              else pure (.noneResp, dst)
  | .roQuery sec =>
      if roMode then pure (.drKeyResp (P.hkdfDerive96 sec), dst)
      else pure (.noneResp, dst)
  | .revealDhSecrets =>
      if allowRevealDh then
        pure (.dhSecretsResp (st.principals.map fun p => p.2.secIKA0)
          (st.spkBundles.map fun p => p.2.spkSk) (st.opkEntries.map fun p => p.2.opkSk)
          (st.sessions.map fun s => s.ekASk), dst)
      else pure (.noneResp, dst)
  | .revealSessionKey sid =>
      match st.sessions.find? fun s => s.sid == sid with
      | some e =>
          if e.tested then pure (.noneResp, dst)
          else
            let st' := { st with sessions := st.sessions.map fun s =>
              if s.sid == sid then { s with revealed := true } else s }
            if isDeadRich st' m then pure (.drKeyResp default, { dst with stBase := st' })
            else
              match m.findInitTag e.sid with
              | none => pure (.drKeyResp e.drKeyReal, { dst with stBase := st' })
              | some t =>
                  match dst.knownLeak.find? fun p => p.1 == t with
                  | some (_, dk) => pure (.drKeyResp dk, { dst with stBase := st' })
                  | none => do
                      let dk ← sampleDRKey96
                      pure (.drKeyResp dk,
                        { dst with stBase := st', knownLeak := (t, dk) :: dst.knownLeak })
      | none =>
          match st.respSessions.find? fun r => r.sid == sid with
          | none => pure (.noneResp, dst)
          | some r =>
              if r.tested then pure (.noneResp, dst)
              else
                let st' := { st with respSessions := st.respSessions.map fun x =>
                  if x.sid == sid then { x with revealed := true } else x }
                if isDeadRich st' m then pure (.drKeyResp default, { dst with stBase := st' })
                else
                  match m.findRespTag r.sid with
                  | none => pure (.drKeyResp r.drKeyReal, { dst with stBase := st' })
                  | some t =>
                      match dst.knownLeak.find? fun p => p.1 == t with
                      | some (_, dk) => pure (.drKeyResp dk, { dst with stBase := st' })
                      | none => do
                          let dk ← sampleDRKey96
                          pure (.drKeyResp dk,
                            { dst with stBase := st', knownLeak := (t, dk) :: dst.knownLeak })
  | .registerKey sk =>
      if sk.length == 32 then
        let pk := P.x25519Base sk
        pure (.pkResp pk, { dst with stBase := { st with advKeysP8 := P.pow8 pk :: st.advKeysP8 } })
      else pure (.noneResp, dst)
  | .revealSpkSk u j =>
      match st.spkBundles.find? fun p => p.1 == (u.val, j.val) with
      | none => pure (.noneResp, dst)
      | some (_, hit) =>
          let spks' := st.spkBundles.map fun (idx, b) =>
            if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)
          pure (.spkSkResp hit.spkSk, { dst with stBase := { st with spkBundles := spks' } })

/-- `secb`-independent early-abort deferred simulator. -/
@[expose] def simAbortDef {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh hybridCheck : Bool) :
    OracleComp (unifSpec + keyIndSpec S) Bool → ActiveDefState S → ProbComp (Option Bool)
  | .pure b', dst =>
      if isDeadRich dst.stBase dst.hmeta || !activeAllTestedClean hybridCheck dst.stBase then pure none
      else pure (some b')
  | .queryBind q k, dst =>
      match q with
      | .inl u =>
          (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v =>
            simAbortDef P M_send roMode allowRevealDh hybridCheck (k v) dst
      | .inr kq =>
          activeDefStep P M_send roMode allowRevealDh kq dst >>= fun (r, dst') =>
            if isDeadRich dst'.stBase dst'.hmeta then pure none
            else simAbortDef P M_send roMode allowRevealDh hybridCheck (k r) dst'

-- Helpers for `assembleState` lookup/map commutation
private theorem find?_map_assembleInit_sid {S : Setup} (m : Hop4Meta S)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveInitSess S)) (sid : SessionId S) :
    (l.map (assembleInit m pm rm)).find? (fun s => s.sid == sid) =
      (l.find? (fun s => s.sid == sid)).map (assembleInit m pm rm) := by
  induction l with
  | nil => rfl
  | cons s xs ih =>
      have hS : (assembleInit m pm rm s).sid = s.sid := rfl
      simp only [List.map_cons, List.find?_cons, hS]; cases s.sid == sid <;> simp [ih]

private theorem find?_map_assembleResp_sid {S : Setup} (m : Hop4Meta S)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveRespSess S)) (sid : SessionId S) :
    (l.map (assembleResp m pm rm)).find? (fun r => r.sid == sid) =
      (l.find? (fun r => r.sid == sid)).map (assembleResp m pm rm) := by
  induction l with
  | nil => rfl
  | cons r xs ih =>
      have hR : (assembleResp m pm rm r).sid = r.sid := rfl
      simp only [List.map_cons, List.find?_cons, hR]; cases r.sid == sid <;> simp [ih]

private theorem find?_map_assembleInit_pKeys {S : Setup} (m : Hop4Meta S)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveInitSess S)) (pk : ActivePKeys) :
    (l.map (assembleInit m pm rm)).find? (fun s => s.pKeys == pk) =
      (l.find? (fun s => s.pKeys == pk)).map (assembleInit m pm rm) := by
  induction l with
  | nil => rfl
  | cons s xs ih =>
      have hS : (assembleInit m pm rm s).pKeys = s.pKeys := rfl
      simp only [List.map_cons, List.find?_cons, hS]; cases s.pKeys == pk <;> simp [ih]

private theorem find?_map_assembleResp_pKeys {S : Setup} (m : Hop4Meta S)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveRespSess S)) (pk : ActivePKeys) :
    (l.map (assembleResp m pm rm)).find? (fun r => pk == r.pKeys) =
      (l.find? (fun r => pk == r.pKeys)).map (assembleResp m pm rm) := by
  induction l with
  | nil => rfl
  | cons r xs ih =>
      have hR : (assembleResp m pm rm r).pKeys = r.pKeys := rfl
      simp only [List.map_cons, List.find?_cons, hR]; cases pk == r.pKeys <;> simp [ih]

private theorem map_assembleInit_cons_prf {S : Setup} (m : Hop4Meta S)
    (t : ActiveTag) (dk : DRKey) (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveInitSess S)) (hNe : ∀ s ∈ l, ∀ t', m.findInitTag s.sid = some t' → t ≠ t') :
    l.map (assembleInit m ((t, dk) :: pm) rm) = l.map (assembleInit m pm rm) := by
  refine List.map_congr_left fun s hs => ?_
  unfold assembleInit
  cases hF : m.findInitTag s.sid with
  | none => rfl
  | some t' => simp only [lookupKey_cons_ne pm dk (hNe s hs t' hF)]

private theorem map_assembleResp_cons_prf {S : Setup} (m : Hop4Meta S)
    (t : ActiveTag) (dk : DRKey) (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveRespSess S)) (hNe : ∀ r ∈ l, ∀ t', m.findRespTag r.sid = some t' → t ≠ t') :
    l.map (assembleResp m ((t, dk) :: pm) rm) = l.map (assembleResp m pm rm) := by
  refine List.map_congr_left fun r hr => ?_
  unfold assembleResp
  cases hF : m.findRespTag r.sid with
  | none => rfl
  | some t' => simp only [lookupKey_cons_ne pm dk (hNe r hr t' hF)]

private theorem map_assembleInit_cons_rand {S : Setup} (m : Hop4Meta S)
    (pk : ActivePKeys) (dk : DRKey) (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveInitSess S)) (hNe : ∀ s ∈ l, pk ≠ s.pKeys) :
    l.map (assembleInit m pm ((pk, dk) :: rm)) = l.map (assembleInit m pm rm) := by
  refine List.map_congr_left fun s hs => ?_
  unfold assembleInit
  simp only [lookupKey_cons_ne rm dk (hNe s hs)]

private theorem map_assembleResp_cons_rand {S : Setup} (m : Hop4Meta S)
    (pk : ActivePKeys) (dk : DRKey) (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveRespSess S)) (hNe : ∀ r ∈ l, pk ≠ r.pKeys) :
    l.map (assembleResp m pm ((pk, dk) :: rm)) = l.map (assembleResp m pm rm) := by
  refine List.map_congr_left fun r hr => ?_
  unfold assembleResp
  simp only [lookupKey_cons_ne rm dk (hNe r hr)]

private theorem map_assembleInit_cons_meta {S : Setup} {m : Hop4Meta S}
    {entry : SessionId S × Bytes × Option ActiveTag}
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveInitSess S)) (hNe : ∀ s ∈ l, entry.1 ≠ s.sid) :
    l.map (assembleInit { m with initMeta := entry :: m.initMeta } pm rm) =
      l.map (assembleInit m pm rm) := by
  refine List.map_congr_left fun s hs => ?_
  unfold assembleInit Hop4Meta.findInitTag
  simp [beq_false_of_ne (hNe s hs)]

private theorem map_assembleInit_cons_meta_dh2 {S : Setup} {m : Hop4Meta S}
    {entry : SessionId S × Bytes × Option ActiveTag} {bd : Bool}
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveInitSess S)) (hNe : ∀ s ∈ l, entry.1 ≠ s.sid) :
    l.map (assembleInit { m with initMeta := entry :: m.initMeta, badDh2 := bd } pm rm) =
      l.map (assembleInit m pm rm) := by
  refine List.map_congr_left fun s hs => ?_
  unfold assembleInit Hop4Meta.findInitTag
  simp [beq_false_of_ne (hNe s hs)]

private theorem map_assembleResp_cons_meta {S : Setup} {m : Hop4Meta S}
    {entry : SessionId S × Option ActiveTag}
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveRespSess S)) (hNe : ∀ r ∈ l, entry.1 ≠ r.sid) :
    l.map (assembleResp { m with respMeta := entry :: m.respMeta } pm rm) =
      l.map (assembleResp m pm rm) := by
  refine List.map_congr_left fun r hr => ?_
  unfold assembleResp Hop4Meta.findRespTag
  simp [beq_false_of_ne (hNe r hr)]

private theorem evalDistEq_fill_nochange {S : Setup} {P : Primitives} {M_send : Nat}
    {secb : Bool} {dst dst' : ActiveDefState S} {r : KeyIndResponse}
    {contRich : KeyIndResponse → ActiveCoreState S → Hop4Meta S → ProbComp (Option Bool)}
    {contDef : KeyIndResponse → ActiveDefState S → ProbComp (Option Bool)}
    (hInv' : isDeadRich dst'.stBase dst'.hmeta = false → DefInv P M_send dst')
    (hCont : ∀ r0 dst0, isDeadRich dst0.stBase dst0.hmeta = false → DefInv P M_send dst0 →
      (fill secb dst0 >>= fun (st0, m0) => contRich r0 st0 m0) =ᵈ contDef r0 dst0)
    (hDeadRich : ∀ r0 st0 m0, isDeadRich st0 m0 = true → contRich r0 st0 m0 = pure none)
    (hDeadDef : ∀ r0 dst0, isDeadRich dst0.stBase dst0.hmeta = true → contDef r0 dst0 = pure none)
    (hSameKeys : dst'.prfTags = dst.prfTags ∧ dst'.randKeys = dst.randKeys ∧
      prfKnown secb dst' = prfKnown secb dst ∧ randKnown secb dst' = randKnown secb dst) :
    (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
      fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
      contRich r (assembleState secb pm rm dst').1 (assembleState secb pm rm dst').2) =ᵈ
      contDef r dst' := by
  rcases hSameKeys with ⟨hPT, hRK, hPK, hRKw⟩
  cases hD : isDeadRich dst'.stBase dst'.hmeta with
  | true =>
      rw [hDeadDef r dst' hD]
      refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
        (evalDistEq_bind_right_of_mem_support _ fun rm _ => by
          rw [hDeadRich r _ _ (by rw [isDeadRich_assembleState]; exact hD)]).trans
          (evalDistEq_bind_const _ _)).trans (evalDistEq_bind_const _ _)
  | false =>
      have hF : (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
          fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
          contRich r (assembleState secb pm rm dst').1 (assembleState secb pm rm dst').2) =
          (fill secb dst' >>= fun (st0, m0) => contRich r st0 m0) := by
        unfold fill; rw [hPT, hRK, hPK, hRKw]; simp [bind_assoc]
      rw [hF]
      exact hCont r dst' hD (hInv' hD)

set_option maxHeartbeats 1600000 in
/-- Single-step commutation between `fill secb dst >>= activePrfRichStep` and `activeDefStep dst`
modulo early-abort (`isDeadRich`). -/
theorem fill_step_commute {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh : Bool)
    (q : KeyIndQuery S) (secb : Bool) (dst : ActiveDefState S)
    (hInv : DefInv P M_send dst) (hAlive : isDeadRich dst.stBase dst.hmeta = false)
    (contRich : KeyIndResponse → ActiveCoreState S → Hop4Meta S → ProbComp (Option Bool))
    (contDef : KeyIndResponse → ActiveDefState S → ProbComp (Option Bool))
    (hCont : ∀ r dst', isDeadRich dst'.stBase dst'.hmeta = false → DefInv P M_send dst' →
      (fill secb dst' >>= fun (st', m') => contRich r st' m') =ᵈ contDef r dst')
    (hDeadRich : ∀ r st' m', isDeadRich st' m' = true → contRich r st' m' = pure none)
    (hDeadDef : ∀ r dst', isDeadRich dst'.stBase dst'.hmeta = true → contDef r dst' = pure none) :
    (fill secb dst >>= fun (st, m) =>
      (activePrfRichStep P M_send roMode allowRevealDh q st).run m >>= fun ((r, st'), m') =>
        contRich r st' m') =ᵈ
      (activeDefStep P M_send roMode allowRevealDh q dst >>= fun (r, dst') =>
        contDef r dst') := by
  have hNoPk : dst.hmeta.badPk = false := by
    unfold isDeadRich at hAlive; cases h : dst.hmeta.badPk <;> simp [h] at hAlive ⊢
  have hNoDh2 : dst.hmeta.badDh2 = false := by
    unfold isDeadRich at hAlive; cases h : dst.hmeta.badDh2 <;> simp [h] at hAlive ⊢
  -- Reusable helper: transport `DefInv.rich` from a single support step of `activePrfRichStep`
  have hMkRich : ∀ (dst' : ActiveDefState S),
      dst'.prfTags.Nodup →
      (∀ s ∈ dst'.stBase.sessions, ∀ t, dst'.hmeta.findInitTag s.sid = some t → t ∈ dst'.prfTags) →
      (∀ r ∈ dst'.stBase.respSessions, ∀ t, dst'.hmeta.findRespTag r.sid = some t → t ∈ dst'.prfTags) →
      (∃ pm rm pm' rm',
        pm ∈ support (fillList (prfKnown false dst) dst.prfTags) ∧
        rm ∈ support (fillList (randKnown false dst) dst.randKeys) ∧
        pm'.map Prod.fst = dst'.prfTags ∧
        ∃ r, ((r, (assembleState false pm' rm' dst').1), dst'.hmeta) ∈
          support ((activePrfRichStep P M_send roMode allowRevealDh q
            (assembleState false pm rm dst).1).run dst.hmeta)) →
      ∀ s0 p, p ∈ support (fill s0 dst') → RichInv P M_send p.1 p.2 := by
    intro dst' hNd' hInI' hInR' ⟨pm, rm, pm', rm', hpm, hrm, hK', r0, hStep⟩ s0 p hp
    have hMem0 : assembleState false pm rm dst ∈ support (fill false dst) := by
      unfold fill; simp only [mem_support_bind_iff, mem_support_pure_iff]; exact ⟨pm, hpm, rm, hrm, rfl⟩
    have hRich0 := hInv.rich false _ hMem0
    have hRich' := activePrfRichStep_preserves_richInv hP roMode allowRevealDh q _ _ hRich0 _ hStep
    unfold fill at hp
    simp only [mem_support_bind_iff, mem_support_pure_iff] at hp
    rcases hp with ⟨pm2, hpm2, rm2, hrm2, rfl⟩
    exact richInv_assembleState_of_same_keys hNd' hK' (fillList_keys hpm2) hInI' hInR' hRich'
  -- Helper for `prfTags` & `randKeys` update on `initiate` / `accept`
  have hPrfNotKnown : ∀ (t : ActiveTag), t ∉ dst.prfTags →
      (prfKnown secb dst).find? (fun p => p.1 == t) = none := by
    intro t ht
    rw [List.find?_eq_none]
    intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
    unfold prfKnown at hp
    cases secb with
    | false => exact ht (hInv.leakWf p hp).1
    | true =>
        simp only [↓reduceIte, List.mem_append] at hp
        rcases hp with hL | hT
        · exact ht (hInv.leakWf p hL).1
        · exact ht (hInv.testRealWf p hT).1
  have hRandNotKnown : ∀ (pk : ActivePKeys), pk ∉ dst.randKeys →
      (randKnown secb dst).find? (fun p => p.1 == pk) = none := by
    intro pk hpk
    unfold randKnown
    cases secb with
    | true => rfl
    | false =>
        rw [List.find?_eq_none]
        intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
        rcases hInv.testRandWf p hp with ⟨s, hs, _, hPK⟩ | ⟨r, hr, _, hPK⟩
        · exact hpk ((hInv.randKeysMem p.1).mpr (Or.inl ⟨s, hs, hPK⟩))
        · exact hpk ((hInv.randKeysMem p.1).mpr (Or.inr ⟨r, hr, hPK⟩))
  -- Helper for `init` arms
  have hInitStep : ∀ (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput),
      querySid? q = some sid →
      (∀ st m, (activePrfRichStep P M_send roMode allowRevealDh q st).run m =
        (activeInitiateCore P isOpk sid u bu
          (fun st' bu dh1 dh2 dh3 dh4? => do
            match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
            | none =>
                let coins ← StateT.lift sampleBytes32
                match P.kemEncaps bu.pqspkB coins with
                | none => return none
                | some (ss, ct) =>
                    let m0 ← get
                    let dupDh2 := m0.initMeta.any fun p => p.2.1 == dh2
                    set { m0 with initMeta := (sid, dh2, none) :: m0.initMeta, badDh2 := m0.badDh2 || dupDh2 }
                    return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
            | some (_, bE) =>
                match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
                | none => return none
                | some slot =>
                    match activeFirstSlot bE.revSlots slot.ct with
                    | none => return none
                    | some slotMin =>
                        let tag : ActiveTag := ((bE.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
                        let (dk, cache') ← richEvalSlot st' tag
                        let m0 ← get
                        let dupDh2 := m0.initMeta.any fun p => p.2.1 == dh2
                        set { m0 with initMeta := (sid, dh2, some tag) :: m0.initMeta, badDh2 := m0.badDh2 || dupDh2 }
                        return some (slot.ct, dk, cache'))
          st).run m) →
      activeDefStep P M_send roMode allowRevealDh q dst =
        (do
          let st := dst.stBase
          let m := dst.hmeta
          let opkModeOk := if isOpk then bu.opkB?.isSome else bu.opkB?.isNone
          let lenOk :=
            (bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == SignalPqxdh.kyberPkLen) &&
            bu.opkB?.elim true (fun p => p.2.length == 32)
          if !(opkModeOk && lenOk && !(st.sessions.any fun s => s.sid == sid)) then
            return (.noneResp, dst)
          let some (_, uEntry) := st.principals.find? fun p => p.1 == u.val | return (.noneResp, dst)
          let ikBP8 := P.pow8 bu.ikB
          let spkBP8 := P.pow8 bu.spkB
          let opkBP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk
          if !activeKoskBundleOk st.principals st.spkBundles st.opkEntries st.advKeysP8 ikBP8 spkBP8 opkBP8? then
            return (.noneResp, dst)
          let sigPkB := activeResolveSigPk st.principals bu.ikB ikBP8
          if !(P.sigVerify sigPkB (SignalPqxdh.encodeEC bu.spkB) bu.spkSig &&
               P.sigVerify sigPkB (SignalPqxdh.encodeKEM bu.pqspkB) bu.pqspkSig) then
            return (.noneResp, dst)
          let ekASk ← sampleBytes32
          let ekAPk := P.x25519Base ekASk
          let dh1 := P.x25519 uEntry.secIKA0 bu.spkB
          let dh2 := P.x25519 ekASk bu.ikB
          let dh3 := P.x25519 ekASk bu.spkB
          let dh4? := bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk
          let dupDh2 := m.initMeta.any fun p => p.2.1 == dh2
          let fresh := activeIsHonestUncorrupted st.principals ikBP8
          let (spkHon, opkHon, pqspkHon) :=
            activeCheckBundleProv st.principals st.spkBundles st.opkEntries ikBP8 spkBP8 opkBP8? bu.pqspkB
          match st.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
          | none =>
              let coins ← sampleBytes32
              match P.kemEncaps bu.pqspkB coins with
              | none => return (.noneResp, dst)
              | some (ss, kemCt) =>
                  let detDk := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)
                  let pKeys : ActivePKeys :=
                    { ikAP8 := uEntry.ikAPkP8, peerIkP8 := ikBP8, peerSpkP8 := spkBP8,
                      peerOpkP8? := opkBP8?, ekAPk := ekAPk, peerPqspk := bu.pqspkB, kemCt := kemCt }
                  let sess : ActiveInitSess S :=
                    { sid, fresh, spkHon, opkHon, pqspkHon, tested := false, revealed := false,
                      pKeys, ekASk, drKeyReal := detDk, drKeyRand := default }
                  let st' := { st with sessions := sess :: st.sessions, sendCnt := st.sendCnt + 1 }
                  let m' := { m with initMeta := (sid, dh2, none) :: m.initMeta, badDh2 := m.badDh2 || dupDh2 }
                  let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
                  let dst' := { dst with stBase := st', hmeta := m', randKeys := randKeys' }
                  let hdr : HandshakeHdr :=
                    { ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bu.spkId,
                      opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt }
                  match activeFindHonestPrin st.principals ikBP8 with
                  | none => return (.initUnfreshResp detDk hdr, dst')
                  | some _ => return (.hdrResp hdr, dst')
          | some (_, bE) =>
              match bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
              | none => return (.noneResp, dst)
              | some slot =>
                  match activeFirstSlot bE.revSlots slot.ct with
                  | none => return (.noneResp, dst)
                  | some slotMin =>
                      let kemCt := slot.ct
                      let tag : ActiveTag := ((bE.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
                      let pKeys : ActivePKeys :=
                        { ikAP8 := uEntry.ikAPkP8, peerIkP8 := ikBP8, peerSpkP8 := spkBP8,
                          peerOpkP8? := opkBP8?, ekAPk := ekAPk, peerPqspk := bu.pqspkB, kemCt := kemCt }
                      let sess : ActiveInitSess S :=
                        { sid, fresh, spkHon, opkHon, pqspkHon, tested := false, revealed := false,
                          pKeys, ekASk, drKeyReal := default, drKeyRand := default }
                      let st' := { st with sessions := sess :: st.sessions, sendCnt := st.sendCnt + 1 }
                      let m' := { m with initMeta := (sid, dh2, some tag) :: m.initMeta, badDh2 := m.badDh2 || dupDh2 }
                      let prfTags' := if dst.prfTags.any (· == tag) then dst.prfTags else tag :: dst.prfTags
                      let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
                      let hdr : HandshakeHdr :=
                        { ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bu.spkId,
                          opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt }
                      match activeFindHonestPrin st.principals ikBP8 with
                      | some _ =>
                          return (.hdrResp hdr, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
                      | none =>
                          if isDeadRich st' m' then
                            return (.initUnfreshResp default hdr, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
                          else
                            match dst.knownLeak.find? fun p => p.1 == tag with
                            | some (_, dk) =>
                                return (.initUnfreshResp dk hdr, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
                            | none =>
                                let dk ← sampleDRKey96
                                return (.initUnfreshResp dk hdr,
                                  { dst with
                                    stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys',
                                    knownLeak := (tag, dk) :: dst.knownLeak })) →
      (fill secb dst >>= fun (st, m) =>
        (activePrfRichStep P M_send roMode allowRevealDh q st).run m >>= fun ((r, st'), m') =>
          contRich r st' m') =ᵈ
        (activeDefStep P M_send roMode allowRevealDh q dst >>= fun (r, dst') =>
          contDef r dst') := by
    intro isOpk sid u bu _ hRichDef hDefDef
    have hRunIte : ∀ {α : Type} (c : Prop) [Decidable c] (a b : StateT (Hop4Meta S) ProbComp α) (s : Hop4Meta S),
        (if c then a else b).run s = if c then a.run s else b.run s := by
      intro _ c _ a b s; split_ifs <;> rfl
    have hInitPreTrue : ∀ (kdfPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
        StateT (Hop4Meta S) ProbComp (Option (Bytes × DRKey × List ActivePrfEntry))) (st : ActiveCoreState S),
        (!((if isOpk then bu.opkB?.isSome else bu.opkB?.isNone) &&
          ((bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == SignalPqxdh.kyberPkLen) &&
            bu.opkB?.elim true (fun p => p.2.length == 32)) &&
          !(st.sessions.any fun s => s.sid == sid))) = true →
        activeInitiateCore P isOpk sid u bu kdfPlug st = pure (.noneResp, st) := by
      intro kdfPlug st hC
      cases hO : bu.opkB? with
      | none =>
          have hC' : (!((if isOpk then (none : Option (UInt32 × Bytes)).isSome else (none : Option (UInt32 × Bytes)).isNone) &&
              ((bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == SignalPqxdh.kyberPkLen) && true) &&
              !(st.sessions.any fun s => s.sid == sid))) = true := by simpa [hO] using hC
          simp only [activeInitiateCore, hO, hC', ↓reduceIte]
      | some p =>
          have hC' : (!((if isOpk then (some p).isSome else (some p).isNone) &&
              ((bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == SignalPqxdh.kyberPkLen) && (p.2.length == 32)) &&
              !(st.sessions.any fun s => s.sid == sid))) = true := by simpa [hO] using hC
          simp only [activeInitiateCore, hO, hC', ↓reduceIte]
    have hInitPreFalse : ∀ (kdfPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
        StateT (Hop4Meta S) ProbComp (Option (Bytes × DRKey × List ActivePrfEntry))) (st : ActiveCoreState S),
        (!((if isOpk then bu.opkB?.isSome else bu.opkB?.isNone) &&
          ((bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == SignalPqxdh.kyberPkLen) &&
            bu.opkB?.elim true (fun p => p.2.length == 32)) &&
          !(st.sessions.any fun s => s.sid == sid))) = false →
        activeInitiateCore P isOpk sid u bu kdfPlug st =
          (match st.principals.find? fun p => p.1 == u.val with
          | none => pure (.noneResp, st)
          | some (_, uEntry) =>
              if !activeKoskBundleOk st.principals st.spkBundles st.opkEntries st.advKeysP8
                  (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) then
                pure (.noneResp, st)
              else if !(P.sigVerify (activeResolveSigPk st.principals bu.ikB (P.pow8 bu.ikB))
                  (SignalPqxdh.encodeEC bu.spkB) bu.spkSig &&
                  P.sigVerify (activeResolveSigPk st.principals bu.ikB (P.pow8 bu.ikB))
                    (SignalPqxdh.encodeKEM bu.pqspkB) bu.pqspkSig) then
                pure (.noneResp, st)
              else do
                let ekASk ← StateT.lift sampleBytes32
                let ekAPk := P.x25519Base ekASk
                let dh1 := P.x25519 uEntry.secIKA0 bu.spkB
                let dh2 := P.x25519 ekASk bu.ikB
                let dh3 := P.x25519 ekASk bu.spkB
                let dh4? := bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk
                let some (kemCt, drKeyReal, prfCache') ← kdfPlug st bu dh1 dh2 dh3 dh4?
                  | return (.noneResp, st)
                let pKeys : ActivePKeys :=
                  { ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB, peerSpkP8 := P.pow8 bu.spkB,
                    peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                    ekAPk := ekAPk, peerPqspk := bu.pqspkB, kemCt := kemCt }
                let drKeyRand ← StateT.lift (match st.respSessions.find? fun r => pKeys == r.pKeys with
                  | none => sampleDRKey96
                  | some r => pure r.drKeyRand)
                let fresh := activeIsHonestUncorrupted st.principals (P.pow8 bu.ikB)
                let (spkHon, opkHon, pqspkHon) :=
                  activeCheckBundleProv st.principals st.spkBundles st.opkEntries (P.pow8 bu.ikB)
                    (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB
                let sess : ActiveInitSess S :=
                  { sid, fresh, spkHon, opkHon, pqspkHon, tested := false, revealed := false,
                    pKeys, ekASk, drKeyReal, drKeyRand }
                let st' := { st with sessions := sess :: st.sessions, sendCnt := st.sendCnt + 1, prfCache := prfCache' }
                let hdr : HandshakeHdr :=
                  { ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bu.spkId,
                    opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt }
                match activeFindHonestPrin st.principals (P.pow8 bu.ikB) with
                | none => return (.initUnfreshResp drKeyReal hdr, st')
                | some _ => return (.hdrResp hdr, st')) := by
      intro kdfPlug st hC
      cases hO : bu.opkB? with
      | none =>
          have hC' : (!((if isOpk then (none : Option (UInt32 × Bytes)).isSome else (none : Option (UInt32 × Bytes)).isNone) &&
              ((bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == SignalPqxdh.kyberPkLen) && true) &&
              !(st.sessions.any fun s => s.sid == sid))) = false := by simpa [hO] using hC
          simp only [activeInitiateCore, hO, hC', Bool.false_eq_true, ↓reduceIte]
          cases st.principals.find? (fun p => p.1 == u.val) <;> rfl
      | some p =>
          have hC' : (!((if isOpk then (some p).isSome else (some p).isNone) &&
              ((bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == SignalPqxdh.kyberPkLen) && (p.2.length == 32)) &&
              !(st.sessions.any fun s => s.sid == sid))) = false := by simpa [hO] using hC
          simp only [activeInitiateCore, hO, hC', Bool.false_eq_true, ↓reduceIte]
          cases st.principals.find? (fun p => p.1 == u.val) <;> rfl
    rw [hDefDef]
    simp only [hRichDef, fill, bind_assoc, pure_bind]
    have hAnySid : ∀ pm rm, ((dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).any fun s => s.sid == sid) =
        dst.stBase.sessions.any fun s => s.sid == sid := fun _ _ => by
      simp [List.any_map, Function.comp_def, assembleInit]
    by_cases hPre : (!((if isOpk then bu.opkB?.isSome else bu.opkB?.isNone) &&
        ((bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == SignalPqxdh.kyberPkLen) &&
          bu.opkB?.elim true (fun p => p.2.length == 32)) &&
        !(dst.stBase.sessions.any fun s => s.sid == sid))) = true
    · have hInitT : ∀ pm rm (kdfPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
          StateT (Hop4Meta S) ProbComp (Option (Bytes × DRKey × List ActivePrfEntry))),
          activeInitiateCore P isOpk sid u bu kdfPlug (assembleState secb pm rm dst).1 =
            pure (.noneResp, (assembleState secb pm rm dst).1) := fun pm rm kdfPlug =>
        hInitPreTrue kdfPlug _ (by rw [assembleState]; dsimp only; rw [hAnySid]; exact hPre)
      simp only [hPre, ↓reduceIte, hInitT, StateT.run_pure, pure_bind]
      exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
    · have hInitF : ∀ pm rm (kdfPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
          StateT (Hop4Meta S) ProbComp (Option (Bytes × DRKey × List ActivePrfEntry))),
          activeInitiateCore P isOpk sid u bu kdfPlug (assembleState secb pm rm dst).1 = _ := fun pm rm kdfPlug =>
        hInitPreFalse kdfPlug _ (by rw [assembleState]; dsimp only; rw [hAnySid]; exact Bool.eq_false_iff.mpr hPre)
      simp only [eq_false hPre, ↓reduceIte, hInitF]
      simp only [assembleState]
      have hSidNotIn : ∀ s ∈ dst.stBase.sessions, sid ≠ s.sid := by
        intro s hs hEq
        have hA : (dst.stBase.sessions.any fun x => x.sid == sid) = true :=
          List.any_eq_true.mpr ⟨s, hs, beq_iff_eq.mpr hEq.symm⟩
        simp [hA] at hPre
      cases hFU : dst.stBase.principals.find? fun p => p.1 == u.val with
      | none =>
          simp only [StateT.run_pure, pure_bind]
          exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
      | some uPair =>
          rcases uPair with ⟨uIdx, uEntry⟩
          by_cases hKosk : (!activeKoskBundleOk dst.stBase.principals dst.stBase.spkBundles
              dst.stBase.opkEntries dst.stBase.advKeysP8 (P.pow8 bu.ikB) (P.pow8 bu.spkB)
              (bu.opkB?.map fun (_, opk) => P.pow8 opk)) = true
          · simp only [hKosk, ↓reduceIte, StateT.run_pure, pure_bind]
            exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
          · simp only [eq_false hKosk, ↓reduceIte]
            by_cases hSig : (!(P.sigVerify (activeResolveSigPk dst.stBase.principals bu.ikB (P.pow8 bu.ikB))
                (SignalPqxdh.encodeEC bu.spkB) bu.spkSig &&
                P.sigVerify (activeResolveSigPk dst.stBase.principals bu.ikB (P.pow8 bu.ikB))
                  (SignalPqxdh.encodeKEM bu.pqspkB) bu.pqspkSig)) = true
            · simp only [hSig, ↓reduceIte, StateT.run_pure, pure_bind]
              exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
            · simp only [eq_false hSig, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                bind_assoc, pure_bind]
              refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                evalDistEq_bind_bind_swap (fillList (randKnown secb dst) dst.randKeys) sampleBytes32 _).trans ?_
              refine (evalDistEq_bind_bind_swap (fillList (prfKnown secb dst) dst.prfTags) sampleBytes32 _).trans ?_
              refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun ekASk hEk => ?_
              -- Shared helper: handle the `drKeyRand` lookup/sample once `kemCt, dk, pm', tag?, dstBase'` are fixed
              have hFinishInit :
                  ∀ (kemCt : Bytes) (tag? : Option ActiveTag) (detDk : DRKey)
                    (prfTags' : List ActiveTag) (knownLeak' : List (ActiveTag × DRKey))
                    (hdr : HandshakeHdr) (respR : DRKey → KeyIndResponse)
                    (dh2 : Bytes)
                    (hTagsNd' : prfTags'.Nodup)
                    (hTagsSub : ∀ t, t ∈ dst.prfTags → t ∈ prfTags')
                    (hTagIn' : ∀ t, tag? = some t → t ∈ prfTags')
                    (hLeakWf' : ∀ p ∈ knownLeak', p.1 ∈ prfTags' ∧
                      (p ∈ dst.knownLeak ∨
                        (tag? = some p.1 ∧ activeIsHonestUncorrupted dst.stBase.principals (P.pow8 bu.ikB) = false)))
                    (hBaseStep : ∀ pm0 rm0,
                      pm0 ∈ support (fillList (prfKnown false dst) dst.prfTags) →
                      rm0 ∈ support (fillList (randKnown false dst) dst.randKeys) →
                      ∃ pm' dk0, pm'.map Prod.fst = prfTags' ∧
                        (match tag? with | some t => dk0 = lookupKey pm' t | none => dk0 = detDk) ∧
                        (∀ s ∈ dst.stBase.sessions,
                          assembleInit { dst.hmeta with
                            initMeta := (sid, dh2, tag?) :: dst.hmeta.initMeta,
                            badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == dh2 } pm' rm0 s =
                          assembleInit dst.hmeta pm0 rm0 s) ∧
                        (∀ r ∈ dst.stBase.respSessions,
                          assembleResp { dst.hmeta with
                            initMeta := (sid, dh2, tag?) :: dst.hmeta.initMeta,
                            badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == dh2 } pm' rm0 r =
                          assembleResp dst.hmeta pm0 rm0 r) ∧
                        ∃ (_drkR : DRKey), ∃ rm',
                          rm'.map Prod.fst = (if dst.randKeys.any (· == {
                            ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB,
                            peerSpkP8 := P.pow8 bu.spkB, peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                            ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB, kemCt := kemCt }) then dst.randKeys
                            else {
                              ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB,
                              peerSpkP8 := P.pow8 bu.spkB, peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                              ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB, kemCt := kemCt } :: dst.randKeys) ∧
                          ((respR dk0,
                            (assembleState false pm' rm'
                              { dst with
                                stBase := { dst.stBase with
                                  sessions := {
                                    sid, fresh := activeIsHonestUncorrupted dst.stBase.principals (P.pow8 bu.ikB),
                                    spkHon := (activeCheckBundleProv dst.stBase.principals dst.stBase.spkBundles dst.stBase.opkEntries
                                      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).1,
                                    opkHon := (activeCheckBundleProv dst.stBase.principals dst.stBase.spkBundles dst.stBase.opkEntries
                                      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).2.1,
                                    pqspkHon := (activeCheckBundleProv dst.stBase.principals dst.stBase.spkBundles dst.stBase.opkEntries
                                      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).2.2,
                                    tested := false, revealed := false,
                                    pKeys := {
                                      ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB,
                                      peerSpkP8 := P.pow8 bu.spkB, peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                                      ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB, kemCt := kemCt },
                                    ekASk := ekASk, drKeyReal := detDk, drKeyRand := default } :: dst.stBase.sessions,
                                  sendCnt := dst.stBase.sendCnt + 1 },
                                hmeta := { dst.hmeta with
                                  initMeta := (sid, dh2, tag?) :: dst.hmeta.initMeta,
                                  badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == dh2 },
                                prfTags := prfTags',
                                randKeys := if dst.randKeys.any (· == {
                                    ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB,
                                    peerSpkP8 := P.pow8 bu.spkB, peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                                    ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB, kemCt := kemCt }) then dst.randKeys
                                  else {
                                    ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB,
                                    peerSpkP8 := P.pow8 bu.spkB, peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                                    ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB, kemCt := kemCt } :: dst.randKeys,
                                knownLeak := knownLeak' }).1),
                            { dst.hmeta with
                              initMeta := (sid, dh2, tag?) :: dst.hmeta.initMeta,
                              badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == dh2 }) ∈
                            support ((activePrfRichStep P M_send roMode allowRevealDh q
                              (assembleState false pm0 rm0 dst).1).run dst.hmeta))
                    (pm' : List (ActiveTag × DRKey)) (dk : DRKey)
                    (hPm'K : pm'.map Prod.fst = prfTags')
                    (hDkMatch : match tag? with | some t => dk = lookupKey pm' t | none => dk = detDk)
                    (hOldI : ∀ s ∈ dst.stBase.sessions,
                      assembleInit { dst.hmeta with
                        initMeta := (sid, dh2, tag?) :: dst.hmeta.initMeta,
                        badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == dh2 } pm' [] s =
                      assembleInit dst.hmeta pm' [] s),
                    let pKeys : ActivePKeys :=
                      { ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB, peerSpkP8 := P.pow8 bu.spkB,
                        peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                        ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB, kemCt := kemCt }
                    let sess : ActiveInitSess S :=
                      { sid, fresh := activeIsHonestUncorrupted dst.stBase.principals (P.pow8 bu.ikB),
                        spkHon := (activeCheckBundleProv dst.stBase.principals dst.stBase.spkBundles dst.stBase.opkEntries
                          (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).1,
                        opkHon := (activeCheckBundleProv dst.stBase.principals dst.stBase.spkBundles dst.stBase.opkEntries
                          (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).2.1,
                        pqspkHon := (activeCheckBundleProv dst.stBase.principals dst.stBase.spkBundles dst.stBase.opkEntries
                          (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).2.2,
                        tested := false, revealed := false, pKeys, ekASk, drKeyReal := detDk, drKeyRand := default }
                    let st' := { dst.stBase with sessions := sess :: dst.stBase.sessions, sendCnt := dst.stBase.sendCnt + 1 }
                    let m' := { dst.hmeta with
                      initMeta := (sid, dh2, tag?) :: dst.hmeta.initMeta,
                      badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == dh2 }
                    let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
                    let dst' := { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys', knownLeak := knownLeak' }
                    isDeadRich st' m' = false →
                    (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                      (match (dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm)).find? fun r => pKeys == r.pKeys with
                       | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drKeyRand =>
                        contRich (respR dk)
                          { dst.stBase with
                            secb := secb,
                            sessions := { sess with drKeyReal := dk, drKeyRand := drKeyRand } ::
                              dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm),
                            respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm),
                            sendCnt := dst.stBase.sendCnt + 1,
                            prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } m') =ᵈ
                      (fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                        contRich (respR dk) (assembleState secb pm' rm' dst').1 m') := by
                intro kemCt tag? detDk prfTags' knownLeak' hdr respR dh2 hTagsNd' hTagsSub hTagIn' hLeakWf'
                  hBaseStep pm' dk hPm'K hDkMatch _
                dsimp only
                intro hAlive'
                set pKeys : ActivePKeys :=
                  { ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB, peerSpkP8 := P.pow8 bu.spkB,
                    peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                    ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB, kemCt := kemCt }
                set m' : Hop4Meta S := { dst.hmeta with
                  initMeta := (sid, dh2, tag?) :: dst.hmeta.initMeta,
                  badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == dh2 }
                have hNoDh2' : m'.badDh2 = false := by
                  unfold isDeadRich at hAlive'; cases h : m'.badDh2 <;> simp [h] at hAlive' ⊢
                have hRandKnownEq : ∀ st0, randKnown secb { dst with
                    stBase := st0, hmeta := m', prfTags := prfTags',
                    randKeys := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys,
                    knownLeak := knownLeak' } = randKnown secb dst := fun _ => by
                  cases secb <;> rfl
                rw [hRandKnownEq]
                cases hInRK : dst.randKeys.any (· == pKeys) with
                | true =>
                    simp only [↓reduceIte]
                    have hPKMem : pKeys ∈ dst.randKeys := by
                      rcases List.any_eq_true.mp hInRK with ⟨pk0, hM, hEq⟩
                      exact (beq_iff_eq.mp hEq) ▸ hM
                    -- Since `m'.badDh2 = false`, no existing initiator has `pKeys` (via `init_pKeys_inj` on the post-state!)
                    have hExResp : ∃ r0 ∈ dst.stBase.respSessions, r0.pKeys = pKeys := by
                      rcases (hInv.randKeysMem pKeys).mp hPKMem with ⟨s0, hs0, hEqPK⟩ | hExR
                      · exfalso
                        -- Obtain `RichInv` on post-state using `hBaseStep`
                        obtain ⟨pm0, rm0, hpm0, hrm0, hRich0⟩ := hInv.baseRich
                        obtain ⟨pm1, dk1, _, _, _, _, _, rm1, _, hSt1⟩ := hBaseStep pm0 rm0 hpm0 hrm0
                        have hRich' := activePrfRichStep_preserves_richInv hP roMode allowRevealDh q _ _ hRich0 _ hSt1
                        have hEqS := init_pKeys_inj hP hRich' hNoDh2'
                          List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_map_of_mem hs0)) hEqPK.symm
                        have hSidEq : sid = s0.sid := congrArg ActiveInitSess.sid hEqS
                        exact hSidNotIn s0 hs0 hSidEq
                      · exact hExR
                    rcases hExResp with ⟨r0, hr0, hR0PK⟩
                    cases hFR : dst.stBase.respSessions.find? fun r => pKeys == r.pKeys with
                    | none =>
                        exact absurd (beq_iff_eq.mpr hR0PK.symm) (by simpa using List.find?_eq_none.mp hFR r0 hr0)
                    | some rHit =>
                        have hRHitPK : pKeys = rHit.pKeys := by simpa using List.find?_some hFR
                        refine evalDistEq_bind_right_of_mem_support _ fun rm _ => ?_
                        rw [find?_map_assembleResp_pKeys, hFR]
                        simp only [Option.map_some, pure_bind, assembleResp, ← hRHitPK, assembleState,
                          List.map_cons, assembleInit, Hop4Meta.findInitTag]
                        have hMapI' : dst.stBase.sessions.map (assembleInit m' pm' rm) =
                            dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm) :=
                          List.map_congr_left fun s hs => by
                            unfold assembleInit Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hs)]
                        have hMapR' : dst.stBase.respSessions.map (assembleResp m' pm' rm) =
                            dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm) := rfl
                        rw [hMapI', hMapR']
                        cases hT : tag? <;> simp only [hT] at hDkMatch ⊢ <;>
                          simp only [m', hT, hDkMatch, List.find?_cons, beq_self_eq_true, Option.bind_some] <;> rfl
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hPKNm : pKeys ∉ dst.randKeys := by
                      intro hM
                      have hA : (dst.randKeys.any (· == pKeys)) = true :=
                        List.any_eq_true.mpr ⟨pKeys, hM, beq_self_eq_true pKeys⟩
                      rw [hInRK] at hA; cases hA
                    have hFR : dst.stBase.respSessions.find? (fun r => pKeys == r.pKeys) = none := by
                      rw [List.find?_eq_none]
                      intro r hr; simp only [beq_iff_eq]; intro hEq
                      exact hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
                    have hNoI : ∀ s ∈ dst.stBase.sessions, pKeys ≠ s.pKeys := fun s hs hEq =>
                      hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inl ⟨s, hs, hEq.symm⟩))
                    have hNoR : ∀ r ∈ dst.stBase.respSessions, pKeys ≠ r.pKeys := fun r hr hEq =>
                      hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
                    refine Eq.mp (congrArg (· =ᵈ _) (?_ : _ = _).symm)
                      ((fillList_cons_fresh (randKnown secb dst) pKeys dst.randKeys
                        (hRandNotKnown pKeys hPKNm)).symm.bind_left _)
                    simp only [bind_assoc, pure_bind]
                    refine bind_congr fun rm => ?_
                    rw [find?_map_assembleResp_pKeys, hFR]
                    refine bind_congr fun drKeyRand => ?_
                    simp only [assembleState, List.map_cons, assembleInit, Hop4Meta.findInitTag,
                      lookupKey_cons_self]
                    have hMapI' : dst.stBase.sessions.map (assembleInit m' pm' ((pKeys, drKeyRand) :: rm)) =
                        dst.stBase.sessions.map (assembleInit dst.hmeta pm' ((pKeys, drKeyRand) :: rm)) :=
                      List.map_congr_left fun s hs => by
                        unfold assembleInit Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hs)]
                    have hMapR' : dst.stBase.respSessions.map (assembleResp m' pm' ((pKeys, drKeyRand) :: rm)) =
                        dst.stBase.respSessions.map (assembleResp dst.hmeta pm' ((pKeys, drKeyRand) :: rm)) := rfl
                    rw [hMapI', hMapR',
                      map_assembleInit_cons_rand dst.hmeta pKeys drKeyRand pm' rm dst.stBase.sessions hNoI,
                      map_assembleResp_cons_rand dst.hmeta pKeys drKeyRand pm' rm dst.stBase.respSessions hNoR]
                    cases hT : tag? <;> simp only [hT] at hDkMatch ⊢ <;>
                      simp only [m', hT, hDkMatch, List.find?_cons, beq_self_eq_true, Option.bind_some]
              -- Now split on `dst.stBase.spkBundles.find? (bu.pqspkB == ·.2.pqPk)`!
              cases hFB : dst.stBase.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
              | none =>
                  -- Swap `coins ← sampleBytes32` outside both `fillList`s!
                  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
                  refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                    evalDistEq_bind_bind_swap (fillList (randKnown secb dst) dst.randKeys) sampleBytes32 _).trans ?_
                  refine (evalDistEq_bind_bind_swap (fillList (prfKnown secb dst) dst.prfTags) sampleBytes32 _).trans ?_
                  refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun coins hCoins => ?_
                  cases hEnc : P.kemEncaps bu.pqspkB coins with
                  | none =>
                      simp only [pure_bind]
                      exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
                  | some sc =>
                      rcases sc with ⟨ss, kemCt⟩
                      simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, StateT.run_get,
                        StateT.run_set, bind_assoc, pure_bind]
                      let detDk := P.hkdfDerive96 (buildSecrets (P.x25519 uEntry.secIKA0 bu.spkB)
                        (P.x25519 ekASk bu.ikB) (P.x25519 ekASk bu.spkB)
                        (bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk) ss)
                      let pKeys : ActivePKeys :=
                        { ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB, peerSpkP8 := P.pow8 bu.spkB,
                          peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                          ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB, kemCt := kemCt }
                      let sess : ActiveInitSess S :=
                        { sid, fresh := activeIsHonestUncorrupted dst.stBase.principals (P.pow8 bu.ikB),
                          spkHon := (activeCheckBundleProv dst.stBase.principals dst.stBase.spkBundles dst.stBase.opkEntries
                            (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).1,
                          opkHon := (activeCheckBundleProv dst.stBase.principals dst.stBase.spkBundles dst.stBase.opkEntries
                            (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).2.1,
                          pqspkHon := (activeCheckBundleProv dst.stBase.principals dst.stBase.spkBundles dst.stBase.opkEntries
                            (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).2.2,
                          tested := false, revealed := false, pKeys, ekASk, drKeyReal := detDk, drKeyRand := default }
                      let st' := { dst.stBase with sessions := sess :: dst.stBase.sessions, sendCnt := dst.stBase.sendCnt + 1 }
                      let m' := { dst.hmeta with
                        initMeta := (sid, P.x25519 ekASk bu.ikB, none) :: dst.hmeta.initMeta,
                        badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == P.x25519 ekASk bu.ikB }
                      let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
                      let dst' := { dst with stBase := st', hmeta := m', randKeys := randKeys' }
                      cases hD' : isDeadRich st' m' with
                      | true =>
                          cases hFH : activeFindHonestPrin dst.stBase.principals (P.pow8 bu.ikB) <;>
                            (simp only [StateT.run_pure, pure_bind]; rw [hDeadDef _ dst' hD']
                             refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                               (evalDistEq_bind_right_of_mem_support _ fun rm _ =>
                                 (evalDistEq_bind_right_of_mem_support _ fun drk _ => by
                                   rw [hDeadRich _ _ _ (by
                                     have hEqD : isDeadRich { dst.stBase with
                                         secb := secb,
                                         sessions := { sess with drKeyRand := drk } :: dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                         respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                         sendCnt := dst.stBase.sendCnt + 1,
                                         prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } m' = isDeadRich st' m' := by
                                       simp only [isDeadRich, st', sess, List.any_cons, List.any_map,
                                         Function.comp_def, assembleInit, assembleResp]
                                     rw [hEqD]; exact hD')]).trans (evalDistEq_bind_const _ _)).trans
                                 (evalDistEq_bind_const _ _)).trans (evalDistEq_bind_const _ _))
                      | false =>
                          have hBaseStep : ∀ pm0 rm0,
                              pm0 ∈ support (fillList (prfKnown false dst) dst.prfTags) →
                              rm0 ∈ support (fillList (randKnown false dst) dst.randKeys) →
                              ∃ pm' dk0, pm'.map Prod.fst = dst.prfTags ∧ dk0 = detDk ∧
                                (∀ s ∈ dst.stBase.sessions, assembleInit m' pm' rm0 s = assembleInit dst.hmeta pm0 rm0 s) ∧
                                (∀ r ∈ dst.stBase.respSessions, assembleResp m' pm' rm0 r = assembleResp dst.hmeta pm0 rm0 r) ∧
                                ∃ (_drkR : DRKey), ∃ rm', rm'.map Prod.fst = randKeys' ∧
                                  (((match activeFindHonestPrin dst.stBase.principals (P.pow8 bu.ikB) with
                                     | none => KeyIndResponse.initUnfreshResp dk0 ⟨uEntry.ikAPk, P.x25519Base ekASk, bu.spkId, bu.opkB?.map Prod.fst, bu.pqspkId, kemCt⟩
                                     | some _ => KeyIndResponse.hdrResp ⟨uEntry.ikAPk, P.x25519Base ekASk, bu.spkId, bu.opkB?.map Prod.fst, bu.pqspkId, kemCt⟩),
                                    (assembleState false pm' rm' dst').1), m') ∈
                                    support ((activePrfRichStep P M_send roMode allowRevealDh q
                                      (assembleState false pm0 rm0 dst).1).run dst.hmeta) := by
                            intro pm0 rm0 hpm0 hrm0
                            refine ⟨pm0, detDk, fillList_keys hpm0, rfl,
                              fun s hs => by unfold assembleInit Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hs)],
                              fun _ _ => rfl, ?_⟩
                            cases hFR : dst.stBase.respSessions.find? fun r => pKeys == r.pKeys with
                            | some rHit =>
                                have hRHitPK : pKeys = rHit.pKeys := by simpa using List.find?_some hFR
                                have hIn : dst.randKeys.any (· == pKeys) = true :=
                                  List.any_eq_true.mpr ⟨pKeys, (hInv.randKeysMem pKeys).mpr (Or.inr ⟨rHit, List.mem_of_find?_eq_some hFR, hRHitPK.symm⟩), beq_self_eq_true pKeys⟩
                                refine ⟨lookupKey rm0 pKeys, rm0, by simp [randKeys', hIn, fillList_keys hrm0], ?_⟩
                                rw [hRichDef, hInitPreFalse _ _ (by rw [assembleState]; dsimp only; rw [hAnySid]; exact Bool.eq_false_iff.mpr hPre)]
                                simp only [assembleState, hFU, eq_false hKosk, eq_false hSig, ↓reduceIte,
                                  StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff]
                                refine ⟨ekASk, hEk, (some (kemCt, detDk, pm0.map fun p => (p.1.1, (p.1.2, p.2))), m'), ?_, ?_⟩
                                · simp only [hFB, StateT.run_bind, StateT.run_lift,
                                    bind_assoc, pure_bind, mem_support_bind_iff]
                                  exact ⟨coins, hCoins, by simp [hEnc, m', detDk]⟩
                                · dsimp only
                                  erw [find?_map_assembleResp_pKeys, hFR]
                                  simp only [Option.map_some, assembleResp, ← hRHitPK, StateT.run_bind,
                                    StateT.run_lift, pure_bind]
                                  have hStEq : ({ dst.stBase with
                                      secb := false,
                                      sessions := { sess with drKeyRand := lookupKey rm0 pKeys } :: dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0),
                                      respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0),
                                      sendCnt := dst.stBase.sendCnt + 1,
                                      prfCache := pm0.map fun p => (p.1.1, (p.1.2, p.2)) } : ActiveCoreState S) =
                                      (assembleState false pm0 rm0 dst').1 := by
                                    simp only [assembleState, dst', st', m', sess, List.map_cons, assembleInit,
                                      Hop4Meta.findInitTag, List.find?_cons, beq_self_eq_true, Option.bind_some]
                                    have hMapI : dst.stBase.sessions.map (assembleInit { dst.hmeta with
                                          initMeta := (sid, P.x25519 ekASk bu.ikB, none) :: dst.hmeta.initMeta,
                                          badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == P.x25519 ekASk bu.ikB } pm0 rm0) =
                                        dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0) :=
                                      List.map_congr_left fun s hs => by
                                        unfold assembleInit Hop4Meta.findInitTag; simp [beq_false_of_ne (hSidNotIn s hs)]
                                    rw [hMapI]; rfl
                                  cases activeFindHonestPrin dst.stBase.principals (P.pow8 bu.ikB) <;>
                                    (simp only [StateT.run_pure, mem_support_pure_iff]
                                     exact congrArg (fun x => ((_, x), m')) hStEq.symm)
                            | none =>
                                obtain ⟨drk, hdrk⟩ := support_sampleDRKey96_nonempty
                                cases hIn : dst.randKeys.any (· == pKeys) with
                                | false =>
                                    have hPKNm : pKeys ∉ dst.randKeys := fun hM => by
                                      have hA : (dst.randKeys.any (· == pKeys)) = true :=
                                        List.any_eq_true.mpr ⟨pKeys, hM, beq_self_eq_true pKeys⟩
                                      rw [hIn] at hA; cases hA
                                    have hNoI : ∀ s ∈ dst.stBase.sessions, pKeys ≠ s.pKeys := fun s hs hEq =>
                                      hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inl ⟨s, hs, hEq.symm⟩))
                                    have hNoR : ∀ r ∈ dst.stBase.respSessions, pKeys ≠ r.pKeys := fun r hr hEq =>
                                      hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
                                    refine ⟨drk, (pKeys, drk) :: rm0, by simp [randKeys', hIn, fillList_keys hrm0], ?_⟩
                                    rw [hRichDef, hInitPreFalse _ _ (by rw [assembleState]; dsimp only; rw [hAnySid]; exact Bool.eq_false_iff.mpr hPre)]
                                    simp only [assembleState, hFU, eq_false hKosk, eq_false hSig, ↓reduceIte,
                                      StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff]
                                    refine ⟨ekASk, hEk, (some (kemCt, detDk, pm0.map fun p => (p.1.1, (p.1.2, p.2))), m'), ?_, ?_⟩
                                    · simp only [hFB, StateT.run_bind, StateT.run_lift,
                                        bind_assoc, pure_bind, mem_support_bind_iff]
                                      exact ⟨coins, hCoins, by simp [hEnc, m', detDk]⟩
                                    · dsimp only
                                      erw [find?_map_assembleResp_pKeys, hFR]
                                      simp only [Option.map_none, StateT.run_bind, StateT.run_lift,
                                        bind_assoc, pure_bind, mem_support_bind_iff]
                                      refine ⟨drk, hdrk, ?_⟩
                                      have hStEq : ({ dst.stBase with
                                          secb := false,
                                          sessions := { sess with drKeyRand := drk } :: dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0),
                                          respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0),
                                          sendCnt := dst.stBase.sendCnt + 1,
                                          prfCache := pm0.map fun p => (p.1.1, (p.1.2, p.2)) } : ActiveCoreState S) =
                                          (assembleState false pm0 ((pKeys, drk) :: rm0) dst').1 := by
                                        simp only [assembleState, dst', st', m', sess, List.map_cons, assembleInit,
                                          Hop4Meta.findInitTag, List.find?_cons, beq_self_eq_true, lookupKey_cons_self,
                                          Option.bind_some]
                                        have hMapI : dst.stBase.sessions.map (assembleInit { dst.hmeta with
                                              initMeta := (sid, P.x25519 ekASk bu.ikB, none) :: dst.hmeta.initMeta,
                                              badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == P.x25519 ekASk bu.ikB } pm0 ((pKeys, drk) :: rm0)) =
                                            dst.stBase.sessions.map (assembleInit dst.hmeta pm0 ((pKeys, drk) :: rm0)) :=
                                          List.map_congr_left fun s hs => by
                                            unfold assembleInit Hop4Meta.findInitTag; simp [beq_false_of_ne (hSidNotIn s hs)]
                                        have hMapR : dst.stBase.respSessions.map (assembleResp { dst.hmeta with
                                              initMeta := (sid, P.x25519 ekASk bu.ikB, none) :: dst.hmeta.initMeta,
                                              badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == P.x25519 ekASk bu.ikB } pm0 ((pKeys, drk) :: rm0)) =
                                            dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 ((pKeys, drk) :: rm0)) := rfl
                                        rw [hMapI, hMapR,
                                          map_assembleInit_cons_rand dst.hmeta pKeys drk pm0 rm0 dst.stBase.sessions hNoI,
                                          map_assembleResp_cons_rand dst.hmeta pKeys drk pm0 rm0 dst.stBase.respSessions hNoR]
                                      cases activeFindHonestPrin dst.stBase.principals (P.pow8 bu.ikB) <;>
                                        (simp only [StateT.run_pure, mem_support_pure_iff]
                                         exact congrArg (fun x => ((_, x), m')) hStEq.symm)
                                | true =>
                                    -- Impossible when `isDeadRich st' m' = false`, since `badDh2 = false` forbids duplicate initiator `pKeys`!
                                    exfalso
                                    have hNoDh2' : m'.badDh2 = false := by
                                      unfold isDeadRich at hD'; cases h : m'.badDh2 <;> simp [h] at hD' ⊢
                                    have hPKMem : pKeys ∈ dst.randKeys := by
                                      rcases List.any_eq_true.mp hIn with ⟨pk0, hM, hEq⟩
                                      exact (beq_iff_eq.mp hEq) ▸ hM
                                    rcases (hInv.randKeysMem pKeys).mp hPKMem with ⟨s0, hs0, hEqPK⟩ | ⟨r0, hr0, hEqPK⟩
                                    · -- Directly show `s0.dh2 = P.x25519 ekASk bu.ikB`, contradicting `m'.badDh2 = false`!
                                      have hR0 := hInv.rich false _ (by
                                        unfold fill; simp only [mem_support_bind_iff, mem_support_pure_iff]
                                        exact ⟨pm0, hpm0, rm0, hrm0, rfl⟩)
                                      rcases hR0.initWf _ (List.mem_map_of_mem hs0) with
                                        ⟨_, ikB0, _, _, tag0?, hM0, _, hBase0, _, _, hIk0Len, hIk0P8, ⟨skB, hSkBLen, hSkBP8⟩, _⟩
                                      have hIkBLen : bu.ikB.length = 32 := by
                                        have hPreF := Bool.eq_false_iff.mpr hPre
                                        simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hPreF
                                        tauto
                                      have hDh2Eq : P.x25519 s0.ekASk ikB0 = P.x25519 ekASk bu.ikB := by
                                        simp only [assembleInit] at hBase0
                                        have h1 : P.x25519 s0.ekASk ikB0 = P.x25519 skB pKeys.ekAPk := by
                                          rw [hP.x25519_pow8_congr s0.ekASk ikB0 (P.x25519Base skB) hIk0Len (hP.x25519Base_len skB)
                                            (hIk0P8.symm.trans hSkBP8), hP.x25519_comm, ← hBase0, hEqPK]
                                        have h2 : P.x25519 ekASk bu.ikB = P.x25519 skB pKeys.ekAPk := by
                                          have hP8B : P.pow8 bu.ikB = P.pow8 (P.x25519Base skB) :=
                                            (congrArg ActivePKeys.peerIkP8 hEqPK).symm.trans hSkBP8
                                          rw [hP.x25519_pow8_congr ekASk bu.ikB (P.x25519Base skB) hIkBLen (hP.x25519Base_len skB) hP8B,
                                            hP.x25519_comm]
                                        exact h1.trans h2.symm
                                      have hDupT : (dst.hmeta.initMeta.any fun x => x.2.1 == P.x25519 ekASk bu.ikB) = true :=
                                        List.any_eq_true.mpr ⟨_, hM0, beq_iff_eq.mpr hDh2Eq⟩
                                      simp [m', hDupT] at hNoDh2'
                                    · exact absurd (beq_iff_eq.mpr hEqPK.symm) (by simpa using List.find?_eq_none.mp hFR r0 hr0)
                          -- Prove `DefInv dst'`
                          have hInv' : DefInv P M_send dst' := {
                            rich := hMkRich dst' hInv.prfTagsNd
                              (fun s hs t ht => by
                                rcases List.mem_cons.mp hs with rfl | hsOld
                                · simp [dst', m', sess, Hop4Meta.findInitTag] at ht
                                · have hEq : m'.findInitTag s.sid = dst.hmeta.findInitTag s.sid := by
                                    unfold Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hsOld)]
                                  exact hInv.initTagsIn s hsOld t (hEq.symm.trans ht))
                              hInv.respTagsIn (by
                                obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
                                obtain ⟨pm1, _, hK1, _, _, _, _, rm1, _, hSt1⟩ := hBaseStep pm0 rm0 hpm0 hrm0
                                exact ⟨pm0, rm0, pm1, rm1, hpm0, hrm0, hK1, _, hSt1⟩),
                            prfTagsNd := hInv.prfTagsNd,
                            randKeysNd := by
                              dsimp only [dst', randKeys']
                              cases hIn : dst.randKeys.any (· == pKeys) with
                              | true => simp [hInv.randKeysNd]
                              | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
                                  refine ⟨fun hM => ?_, hInv.randKeysNd⟩
                                  have hA : (dst.randKeys.any (· == pKeys)) = true :=
                                    List.any_eq_true.mpr ⟨pKeys, hM, beq_self_eq_true pKeys⟩
                                  rw [hIn] at hA; exact Bool.noConfusion hA,
                            initTagsIn := fun s hs t ht => by
                              rcases List.mem_cons.mp hs with rfl | hsOld
                              · simp [dst', m', sess, Hop4Meta.findInitTag] at ht
                              · have hEq : m'.findInitTag s.sid = dst.hmeta.findInitTag s.sid := by
                                  unfold Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hsOld)]
                                exact hInv.initTagsIn s hsOld t (hEq.symm.trans ht),
                            respTagsIn := hInv.respTagsIn,
                            randKeysMem := fun pk => by
                              dsimp only [dst', st', randKeys']
                              cases hIn : dst.randKeys.any (· == pKeys) with
                              | true =>
                                  have hPKM : pKeys ∈ dst.randKeys := by
                                    rcases List.any_eq_true.mp hIn with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                  simp only [↓reduceIte, hInv.randKeysMem]
                                  constructor
                                  · rintro (⟨s, hs, h⟩ | hR)
                                    · exact Or.inl ⟨s, List.mem_cons_of_mem _ hs, h⟩
                                    · exact Or.inr hR
                                  · rintro (⟨s, hs, h⟩ | hR)
                                    · rcases List.mem_cons.mp hs with rfl | hs'
                                      · exact (hInv.randKeysMem pk).mp (h ▸ hPKM)
                                      · exact Or.inl ⟨s, hs', h⟩
                                    · exact Or.inr hR
                              | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, hInv.randKeysMem]
                                  constructor
                                  · rintro (rfl | ⟨s, hs, h⟩ | hR)
                                    · exact Or.inl ⟨sess, Or.inl rfl, rfl⟩
                                    · exact Or.inl ⟨s, Or.inr hs, h⟩
                                    · exact Or.inr hR
                                  · rintro (⟨s, hs, h⟩ | hR)
                                    · rcases hs with rfl | hs'
                                      · exact Or.inl h.symm
                                      · exact Or.inr (Or.inl ⟨s, hs', h⟩)
                                    · exact Or.inr (Or.inr hR),
                            leakWf := fun p hp => by
                              obtain ⟨h1, h2⟩ := hInv.leakWf p hp
                              refine ⟨h1, ?_⟩
                              rcases h2 with ⟨s, hs, hT, hB⟩ | hR
                              · left; exact ⟨s, List.mem_cons_of_mem _ hs, by
                                  unfold Hop4Meta.findInitTag; simp [dst', m', beq_false_of_ne (hSidNotIn s hs)]; exact hT, hB⟩
                              · exact Or.inr hR,
                            testRealWf := fun p hp => by
                              obtain ⟨h1, h2⟩ := hInv.testRealWf p hp
                              refine ⟨h1, ?_⟩
                              rcases h2 with ⟨s, hs, hTe, hT⟩ | hR
                              · left; exact ⟨s, List.mem_cons_of_mem _ hs, hTe, by
                                  unfold Hop4Meta.findInitTag; simp [dst', m', beq_false_of_ne (hSidNotIn s hs)]; exact hT⟩
                              · exact Or.inr hR,
                            testRandWf := fun p hp => by
                              rcases hInv.testRandWf p hp with ⟨s, hs, hTe, hPK⟩ | hR
                              · exact Or.inl ⟨s, List.mem_cons_of_mem _ hs, hTe, hPK⟩
                              · exact Or.inr hR,
                            testedSync := ⟨fun s hs hTe => by
                              rcases List.mem_cons.mp hs with rfl | hsOld
                              · simp [sess] at hTe
                              · obtain ⟨t, dk, hT, h1, h2⟩ := hInv.testedSync.1 s hsOld hTe
                                exact ⟨t, dk, by
                                  unfold Hop4Meta.findInitTag; simp [dst', m', beq_false_of_ne (hSidNotIn s hsOld)]; exact hT, h1, h2⟩,
                              hInv.testedSync.2⟩ }
                          -- Apply `hFinishInit` inside `fillList (prfKnown secb dst)`!
                          let hdr : HandshakeHdr :=
                            { ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk, spkId := bu.spkId,
                              opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt }
                          cases hFH : activeFindHonestPrin dst.stBase.principals (P.pow8 bu.ikB) with
                          | none =>
                              simp only [StateT.run_pure, pure_bind]
                              refine (evalDistEq_bind_right_of_mem_support _ fun pm hpm =>
                                hFinishInit kemCt none detDk dst.prfTags dst.knownLeak hdr
                                  (fun dk => .initUnfreshResp dk hdr)
                                  (P.x25519 ekASk bu.ikB) hInv.prfTagsNd (fun _ h => h)
                                  (fun _ h => by cases h) (fun p hp => ⟨(hInv.leakWf p hp).1, Or.inl hp⟩)
                                  (by simpa only [hFH] using hBaseStep) pm detDk (fillList_keys hpm) rfl
                                  (fun s hs => by unfold assembleInit Hop4Meta.findInitTag; simp [beq_false_of_ne (hSidNotIn s hs)])
                                  hD').trans ?_
                              have hC := hCont (.initUnfreshResp detDk hdr) dst' hD' hInv'
                              unfold fill at hC
                              simp only [bind_assoc, pure_bind] at hC
                              exact hC
                          | some _ =>
                              simp only [StateT.run_pure, pure_bind]
                              refine (evalDistEq_bind_right_of_mem_support _ fun pm hpm =>
                                hFinishInit kemCt none detDk dst.prfTags dst.knownLeak hdr
                                  (fun _ => .hdrResp hdr)
                                  (P.x25519 ekASk bu.ikB) hInv.prfTagsNd (fun _ h => h)
                                  (fun _ h => by cases h) (fun p hp => ⟨(hInv.leakWf p hp).1, Or.inl hp⟩)
                                  (by simpa only [hFH] using hBaseStep) pm detDk (fillList_keys hpm) rfl
                                  (fun s hs => by unfold assembleInit Hop4Meta.findInitTag; simp [beq_false_of_ne (hSidNotIn s hs)])
                                  hD').trans ?_
                              have hC := hCont (.hdrResp hdr) dst' hD' hInv'
                              unfold fill at hC
                              simp only [bind_assoc, pure_bind] at hC
                              exact hC
              | some bPair =>
                  rcases bPair with ⟨bKey, bE⟩
                  dsimp only
                  cases hFSl : bE.revSlots.find? fun sl => sl.sIdx == dst.stBase.sendCnt with
                  | none =>
                      simp only [StateT.run_pure, pure_bind]
                      exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
                  | some slot =>
                      dsimp only
                      cases hFirst : activeFirstSlot bE.revSlots slot.ct with
                      | none =>
                          simp only [StateT.run_pure, pure_bind]
                          exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
                      | some slotMin =>
                          dsimp only
                          simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                            StateT.run_pure, bind_assoc, pure_bind]
                          let kemCt := slot.ct
                          let dh1 := P.x25519 uEntry.secIKA0 bu.spkB
                          let dh2 := P.x25519 ekASk bu.ikB
                          let dh3 := P.x25519 ekASk bu.spkB
                          let dh4? := bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk
                          let tag : ActiveTag := ((bE.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
                          let pKeys : ActivePKeys :=
                            { ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB, peerSpkP8 := P.pow8 bu.spkB,
                              peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                              ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB, kemCt := kemCt }
                          let sess : ActiveInitSess S :=
                            { sid, fresh := activeIsHonestUncorrupted dst.stBase.principals (P.pow8 bu.ikB),
                              spkHon := (activeCheckBundleProv dst.stBase.principals dst.stBase.spkBundles dst.stBase.opkEntries
                                (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).1,
                              opkHon := (activeCheckBundleProv dst.stBase.principals dst.stBase.spkBundles dst.stBase.opkEntries
                                (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).2.1,
                              pqspkHon := (activeCheckBundleProv dst.stBase.principals dst.stBase.spkBundles dst.stBase.opkEntries
                                (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).2.2,
                              tested := false, revealed := false, pKeys, ekASk, drKeyReal := default, drKeyRand := default }
                          let st' := { dst.stBase with sessions := sess :: dst.stBase.sessions, sendCnt := dst.stBase.sendCnt + 1 }
                          let m' := { dst.hmeta with
                            initMeta := (sid, dh2, some tag) :: dst.hmeta.initMeta,
                            badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == dh2 }
                          let prfTags' := if dst.prfTags.any (· == tag) then dst.prfTags else tag :: dst.prfTags
                          let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
                          let hdr : HandshakeHdr :=
                            { ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk, spkId := bu.spkId,
                              opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt }
                          -- Helper: check `isDeadRich st' m'` first!
                          cases hD' : isDeadRich st' m' with
                          | true =>
                              -- Both sides abort to `pure none` regardless of `activeFindHonestPrin`!
                              have hEqDead : ∀ pm rm dk drk cache',
                                  isDeadRich { dst.stBase with
                                    secb := secb,
                                    sessions := { sess with drKeyReal := dk, drKeyRand := drk } ::
                                      dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                    respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                    sendCnt := dst.stBase.sendCnt + 1, prfCache := cache' } m' =
                                    isDeadRich st' m' := fun pm rm dk drk cache' => by
                                unfold isDeadRich
                                simp only [List.any_cons, List.any_map, Function.comp_def,
                                  assembleInit, assembleResp]
                                rfl
                              have hRichEvalM : ∀ (st0 : ActiveCoreState S) (t0 : ActiveTag)
                                  (res : DRKey × List ActivePrfEntry) (m0 : Hop4Meta S),
                                  (res, m0) ∈ support ((richEvalSlot st0 t0).run dst.hmeta) →
                                  m0 = dst.hmeta := by
                                intro st0 t0 res m0 hmem
                                unfold richEvalSlot at hmem
                                cases hFC : activeFindPrfCache st0.prfCache t0.1.1 t0.1.2 t0.2 with
                                | some _ =>
                                    simp only [hFC, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hmem
                                    exact hmem.2
                                | none =>
                                    simp only [hFC, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                                      bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff,
                                      Prod.mk.injEq] at hmem
                                    rcases hmem with ⟨_, _, _, rfl⟩
                                    rfl
                              let dst' : ActiveDefState S :=
                                { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' }
                              have hKill : ∀ (respF : DRKey → KeyIndResponse),
                                  (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                    fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                      (richEvalSlot { dst.stBase with
                                          secb := secb,
                                          sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                          respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                          prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                        fun ((dk, cache'), m0) =>
                                          (match (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).find? fun r => pKeys == r.pKeys with
                                           | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                            contRich (respF dk)
                                              { dst.stBase with
                                                secb := secb,
                                                sessions := { sess with drKeyReal := dk, drKeyRand := drk } ::
                                                  dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                sendCnt := dst.stBase.sendCnt + 1, prfCache := cache' }
                                              { m0 with
                                                initMeta := (sid, dh2, some tag) :: m0.initMeta,
                                                badDh2 := m0.badDh2 || m0.initMeta.any fun x => x.2.1 == dh2 }) =ᵈ
                                    (pure none : ProbComp (Option Bool)) := fun respF =>
                                (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                                  (evalDistEq_bind_right_of_mem_support _ fun rm _ =>
                                    (evalDistEq_bind_right_of_mem_support _ fun ((dk, cache'), m0) hm0 =>
                                      (evalDistEq_bind_right_of_mem_support _ fun drk _ => by
                                        have hM0 := hRichEvalM _ _ _ _ hm0
                                        subst hM0
                                        rw [hDeadRich _ _ _ ((hEqDead pm rm dk drk cache').trans hD')]).trans
                                        (evalDistEq_bind_const _ _)).trans
                                      (evalDistEq_bind_const _ _)).trans
                                    (evalDistEq_bind_const _ _)).trans (evalDistEq_bind_const _ _)
                              cases hFH : activeFindHonestPrin dst.stBase.principals (P.pow8 bu.ikB) with
                              | some _ =>
                                  simp only [StateT.run_pure, pure_bind]
                                  rw [show contDef (.hdrResp hdr) _ = pure none from hDeadDef (.hdrResp hdr) dst' hD']
                                  exact hKill (fun _ => .hdrResp hdr)
                              | none =>
                                  simp only [↓reduceIte, StateT.run_pure, pure_bind]
                                  rw [show contDef (.initUnfreshResp default hdr) _ = pure none from hDeadDef _ dst' hD']
                                  exact hKill (fun dk => .initUnfreshResp dk hdr)
                          | false =>
                              -- Post-state is ALIVE! Handle `richEvalSlot` via `fillList`!
                              have hTagsNd' : prfTags'.Nodup := by
                                dsimp only [prfTags']
                                cases hIn : dst.prfTags.any (· == tag) with
                                | true => simp [hInv.prfTagsNd]
                                | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
                                    refine ⟨fun hM => ?_, hInv.prfTagsNd⟩
                                    have hA : (dst.prfTags.any (· == tag)) = true :=
                                      List.any_eq_true.mpr ⟨tag, hM, beq_self_eq_true tag⟩
                                    rw [hIn] at hA; cases hA
                              have hTagsSub : ∀ t, t ∈ dst.prfTags → t ∈ prfTags' := fun t ht => by
                                dsimp only [prfTags']; split_ifs
                                · exact ht
                                · exact List.mem_cons_of_mem _ ht
                              have hTagIn' : tag ∈ prfTags' := by
                                dsimp only [prfTags']
                                cases hIn : dst.prfTags.any (· == tag) with
                                | true =>
                                    rcases List.any_eq_true.mp hIn with ⟨x, hx, hEq⟩
                                    exact (beq_iff_eq.mp hEq) ▸ hx
                                | false => simp
                              have hStepRichEval :
                                  ∀ (knownLeak' : List (ActiveTag × DRKey))
                                    (hLeakWf' : ∀ p ∈ knownLeak', p.1 ∈ prfTags' ∧
                                      (p ∈ dst.knownLeak ∨
                                        (tag = p.1 ∧ activeIsHonestUncorrupted dst.stBase.principals (P.pow8 bu.ikB) = false))),
                                    let dst' := { dst with
                                      stBase := st', hmeta := m', prfTags := prfTags',
                                      randKeys := randKeys', knownLeak := knownLeak' }
                                    DefInv P M_send dst' := fun knownLeak' hLeakWf' => by
                                let dst' := { dst with
                                  stBase := st', hmeta := m', prfTags := prfTags',
                                  randKeys := randKeys', knownLeak := knownLeak' }
                                have hBaseSt : ∀ pm0 rm0,
                                    pm0 ∈ support (fillList (prfKnown false dst) dst.prfTags) →
                                    rm0 ∈ support (fillList (randKnown false dst) dst.randKeys) →
                                    ∃ pm' rm', pm'.map Prod.fst = prfTags' ∧
                                      ∃ r0, ((r0, (assembleState false pm' rm' dst').1), m') ∈
                                        support ((activePrfRichStep P M_send roMode allowRevealDh q
                                          (assembleState false pm0 rm0 dst).1).run dst.hmeta) := by
                                  intro pm0 rm0 hpm0 hrm0
                                  -- Pick `(dk0, pm')` matching `richEvalSlot`
                                  have hPm' : ∃ dk0 pm', pm'.map Prod.fst = prfTags' ∧
                                      dk0 = lookupKey pm' tag ∧
                                      ((dk0, pm'.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta) ∈
                                        support ((richEvalSlot (assembleState false pm0 rm0 dst).1 tag).run dst.hmeta) ∧
                                      (∀ s ∈ dst.stBase.sessions, assembleInit dst.hmeta pm' rm0 s = assembleInit dst.hmeta pm0 rm0 s) ∧
                                      (∀ r ∈ dst.stBase.respSessions, assembleResp dst.hmeta pm' rm0 r = assembleResp dst.hmeta pm0 rm0 r) := by
                                    cases hInT : dst.prfTags.any (· == tag) with
                                    | true =>
                                        have hTM : tag ∈ dst.prfTags := by
                                          rcases List.any_eq_true.mp hInT with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                        refine ⟨lookupKey pm0 tag, pm0, by simp [prfTags', hInT, fillList_keys hpm0], rfl, ?_,
                                          fun _ _ => rfl, fun _ _ => rfl⟩
                                        unfold richEvalSlot
                                        simp only [assembleState]
                                        rw [activeFindPrfCache_of_fillList_mem hpm0 hTM]; simp
                                    | false =>
                                        have hTNm : tag ∉ dst.prfTags := fun hM => by
                                          have hA : (dst.prfTags.any (· == tag)) = true :=
                                            List.any_eq_true.mpr ⟨tag, hM, beq_self_eq_true tag⟩
                                          rw [hInT] at hA; cases hA
                                        obtain ⟨dk0, hdk0⟩ := support_sampleDRKey96_nonempty
                                        refine ⟨dk0, (tag, dk0) :: pm0, by simp [prfTags', hInT, fillList_keys hpm0],
                                          (lookupKey_cons_self pm0 tag dk0).symm, ?_,
                                          fun s hs => by
                                            unfold assembleInit
                                            cases hF : dst.hmeta.findInitTag s.sid with
                                            | none => rfl
                                            | some t0 =>
                                                have hNe : tag ≠ t0 := fun h => hTNm (h ▸ hInv.initTagsIn s hs t0 hF)
                                                simp [lookupKey_cons_ne pm0 dk0 hNe],
                                          fun r hr => by
                                            unfold assembleResp
                                            cases hF : dst.hmeta.findRespTag r.sid with
                                            | none => rfl
                                            | some t0 =>
                                                have hNe : tag ≠ t0 := fun h => hTNm (h ▸ hInv.respTagsIn r hr t0 hF)
                                                simp [lookupKey_cons_ne pm0 dk0 hNe]⟩
                                        unfold richEvalSlot
                                        simp only [assembleState]
                                        rw [activeFindPrfCache_of_fillList_not_mem hpm0 hTNm]
                                        simp; exact hdk0
                                  rcases hPm' with ⟨dk0, pm', hK', hDk0, hRichSl, hOldI, hOldR⟩
                                  -- Pick `rm'` matching `drKeyRand`
                                  cases hFR : dst.stBase.respSessions.find? fun r => pKeys == r.pKeys with
                                  | some rHit =>
                                      have hRHitPK : pKeys = rHit.pKeys := by simpa using List.find?_some hFR
                                      refine ⟨pm', rm0, hK',
                                        match activeFindHonestPrin dst.stBase.principals (P.pow8 bu.ikB) with
                                        | some _ => .hdrResp hdr
                                        | none => .initUnfreshResp dk0 hdr, ?_⟩
                                      rw [hRichDef, hInitPreFalse _ _ (by rw [assembleState]; dsimp only; rw [hAnySid]; exact Bool.eq_false_iff.mpr hPre)]
                                      simp only [assembleState, hFU, eq_false hKosk, eq_false hSig, ↓reduceIte,
                                        StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff]
                                      refine ⟨ekASk, hEk, (some (kemCt, dk0, pm'.map fun p => (p.1.1, (p.1.2, p.2))), m'), ?_, ?_⟩
                                      · simp only [hFB, hFSl, hFirst, StateT.run_bind, StateT.run_get, StateT.run_set,
                                          pure_bind, mem_support_bind_iff]
                                        exact ⟨((dk0, pm'.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta),
                                          by simpa only [assembleState, tag, dh1, dh2, dh3, dh4?] using hRichSl,
                                          by simp only [StateT.run_pure, mem_support_pure_iff]; rfl⟩
                                      · dsimp only
                                        erw [find?_map_assembleResp_pKeys, hFR]
                                        simp only [Option.map_some, assembleResp, ← hRHitPK, StateT.run_bind,
                                          StateT.run_lift, pure_bind]
                                        have hStEq : ({ dst.stBase with
                                            secb := false,
                                            sessions := { sess with drKeyReal := dk0, drKeyRand := lookupKey rm0 pKeys } ::
                                              dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0),
                                            respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0),
                                            sendCnt := dst.stBase.sendCnt + 1,
                                            prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } : ActiveCoreState S) =
                                            (assembleState false pm' rm0 dst').1 := by
                                          have hFst : m'.findInitTag sess.sid = some tag := by
                                            simp [m', sess, Hop4Meta.findInitTag]
                                          have hMapResp : assembleResp m' = assembleResp dst.hmeta := rfl
                                          simp only [assembleState, dst', st', List.map_cons, assembleInit,
                                            hFst, hMapResp, hDk0]
                                          have hMapM' : dst.stBase.sessions.map (assembleInit m' pm' rm0) =
                                              dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm0) :=
                                            map_assembleInit_cons_meta_dh2 pm' rm0 dst.stBase.sessions hSidNotIn
                                          rw [hMapM', List.map_congr_left fun s hs => hOldI s hs,
                                            List.map_congr_left fun r hr => hOldR r hr]
                                        cases activeFindHonestPrin dst.stBase.principals (P.pow8 bu.ikB) <;>
                                          (simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq]
                                           exact ⟨⟨rfl, hStEq.symm⟩, trivial⟩)
                                  | none =>
                                      obtain ⟨drk, hdrk⟩ := support_sampleDRKey96_nonempty
                                      have hPKNm : pKeys ∉ dst.randKeys := by
                                        intro hPKM
                                        rcases (hInv.randKeysMem pKeys).mp hPKM with ⟨s0, hs0, hEqPK⟩ | ⟨r0, hr0, hEqPK⟩
                                        · have hNoDh2' : m'.badDh2 = false := by
                                            unfold isDeadRich at hD'; cases h : m'.badDh2 <;> simp [h] at hD' ⊢
                                          have hR0 := hInv.rich false _ (by
                                            unfold fill; simp only [mem_support_bind_iff, mem_support_pure_iff]
                                            exact ⟨pm0, hpm0, rm0, hrm0, rfl⟩)
                                          rcases hR0.initWf _ (List.mem_map_of_mem hs0) with
                                            ⟨_, ikB0, _, _, _, hM0, _, hBase0, _, _, hIk0Len, hIk0P8, ⟨skB, hSkBLen, hSkBP8⟩, _⟩
                                          have hIkBLen : bu.ikB.length = 32 := by
                                            have hPreF := Bool.eq_false_iff.mpr hPre
                                            simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hPreF
                                            tauto
                                          have hDh2Eq : P.x25519 s0.ekASk ikB0 = dh2 := by
                                            simp only [assembleInit] at hBase0
                                            have h1 : P.x25519 s0.ekASk ikB0 = P.x25519 skB pKeys.ekAPk := by
                                              rw [hP.x25519_pow8_congr s0.ekASk ikB0 (P.x25519Base skB) hIk0Len (hP.x25519Base_len skB)
                                                (hIk0P8.symm.trans hSkBP8), hP.x25519_comm, ← hBase0, hEqPK]
                                            have h2 : dh2 = P.x25519 skB pKeys.ekAPk := by
                                              have hP8B : P.pow8 bu.ikB = P.pow8 (P.x25519Base skB) :=
                                                (congrArg ActivePKeys.peerIkP8 hEqPK).symm.trans hSkBP8
                                              dsimp only [dh2, pKeys]
                                              rw [hP.x25519_pow8_congr ekASk bu.ikB (P.x25519Base skB) hIkBLen (hP.x25519Base_len skB) hP8B,
                                                hP.x25519_comm]
                                            exact h1.trans h2.symm
                                          have hDupT : (dst.hmeta.initMeta.any fun x => x.2.1 == dh2) = true :=
                                            List.any_eq_true.mpr ⟨_, hM0, beq_iff_eq.mpr hDh2Eq⟩
                                          simp [m', hDupT] at hNoDh2'
                                        · exact absurd (beq_iff_eq.mpr hEqPK.symm) (by simpa using List.find?_eq_none.mp hFR r0 hr0)
                                      have hNoI : ∀ s ∈ dst.stBase.sessions, pKeys ≠ s.pKeys := fun s hs hEq =>
                                        hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inl ⟨s, hs, hEq.symm⟩))
                                      have hNoR : ∀ r ∈ dst.stBase.respSessions, pKeys ≠ r.pKeys := fun r hr hEq =>
                                        hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
                                      refine ⟨pm', (pKeys, drk) :: rm0, hK',
                                        match activeFindHonestPrin dst.stBase.principals (P.pow8 bu.ikB) with
                                        | some _ => .hdrResp hdr
                                        | none => .initUnfreshResp dk0 hdr, ?_⟩
                                      rw [hRichDef, hInitPreFalse _ _ (by rw [assembleState]; dsimp only; rw [hAnySid]; exact Bool.eq_false_iff.mpr hPre)]
                                      simp only [assembleState, hFU, eq_false hKosk, eq_false hSig, ↓reduceIte,
                                        StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff]
                                      refine ⟨ekASk, hEk, (some (kemCt, dk0, pm'.map fun p => (p.1.1, (p.1.2, p.2))), m'), ?_, ?_⟩
                                      · simp only [hFB, hFSl, hFirst, StateT.run_bind, StateT.run_get, StateT.run_set,
                                          pure_bind, mem_support_bind_iff]
                                        exact ⟨((dk0, pm'.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta),
                                          by simpa only [assembleState, tag, dh1, dh2, dh3, dh4?] using hRichSl,
                                          by simp only [StateT.run_pure, mem_support_pure_iff]; rfl⟩
                                      · dsimp only
                                        erw [find?_map_assembleResp_pKeys, hFR]
                                        simp only [Option.map_none, StateT.run_bind, StateT.run_lift,
                                          bind_assoc, pure_bind, mem_support_bind_iff]
                                        refine ⟨drk, hdrk, ?_⟩
                                        have hStEq : ({ dst.stBase with
                                            secb := false,
                                            sessions := { sess with drKeyReal := dk0, drKeyRand := drk } ::
                                              dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0),
                                            respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0),
                                            sendCnt := dst.stBase.sendCnt + 1,
                                            prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } : ActiveCoreState S) =
                                            (assembleState false pm' ((pKeys, drk) :: rm0) dst').1 := by
                                          have hFst : m'.findInitTag sess.sid = some tag := by
                                            simp [m', sess, Hop4Meta.findInitTag]
                                          have hMapResp : assembleResp m' = assembleResp dst.hmeta := rfl
                                          have hLk : lookupKey ((pKeys, drk) :: rm0) sess.pKeys = drk :=
                                            lookupKey_cons_self rm0 pKeys drk
                                          simp only [assembleState, dst', st', List.map_cons, assembleInit,
                                            hFst, hMapResp, hLk, hDk0]
                                          have hMapM' : dst.stBase.sessions.map (assembleInit m' pm' ((pKeys, drk) :: rm0)) =
                                              dst.stBase.sessions.map (assembleInit dst.hmeta pm' ((pKeys, drk) :: rm0)) :=
                                            map_assembleInit_cons_meta_dh2 pm' ((pKeys, drk) :: rm0) dst.stBase.sessions hSidNotIn
                                          rw [hMapM',
                                            map_assembleInit_cons_rand dst.hmeta pKeys drk pm' rm0 dst.stBase.sessions hNoI,
                                            map_assembleResp_cons_rand dst.hmeta pKeys drk pm' rm0 dst.stBase.respSessions hNoR,
                                            List.map_congr_left fun s hs => hOldI s hs,
                                            List.map_congr_left fun r hr => hOldR r hr]
                                        cases activeFindHonestPrin dst.stBase.principals (P.pow8 bu.ikB) <;>
                                          (simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq]
                                           exact ⟨⟨rfl, hStEq.symm⟩, trivial⟩)
                                exact {
                                  rich := hMkRich dst' hTagsNd'
                                    (fun s hs t ht => by
                                      rcases List.mem_cons.mp hs with rfl | hsOld
                                      · simp only [dst', m', sess, Hop4Meta.findInitTag, List.find?_cons, beq_self_eq_true, Option.bind_some, Option.some.injEq] at ht
                                        subst ht; exact hTagIn'
                                      · have hEq : m'.findInitTag s.sid = dst.hmeta.findInitTag s.sid := by
                                          unfold Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hsOld)]
                                        exact hTagsSub t (hInv.initTagsIn s hsOld t (hEq.symm.trans ht)))
                                    (fun r hr t ht => hTagsSub t (hInv.respTagsIn r hr t ht))
                                    (by
                                      obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
                                      obtain ⟨pm1, rm1, hK1, r0, hSt1⟩ := hBaseSt pm0 rm0 hpm0 hrm0
                                      exact ⟨pm0, rm0, pm1, rm1, hpm0, hrm0, hK1, r0, hSt1⟩),
                                  prfTagsNd := hTagsNd',
                                  randKeysNd := by
                                    dsimp only [dst', randKeys']
                                    cases hIn : dst.randKeys.any (· == pKeys) with
                                    | true => simp [hInv.randKeysNd]
                                    | false =>
                                        simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
                                        refine ⟨fun hM => ?_, hInv.randKeysNd⟩
                                        have hA : (dst.randKeys.any (· == pKeys)) = true :=
                                          List.any_eq_true.mpr ⟨pKeys, hM, beq_self_eq_true pKeys⟩
                                        rw [hIn] at hA; exact Bool.noConfusion hA,
                                  initTagsIn := fun s hs t ht => by
                                    rcases List.mem_cons.mp hs with rfl | hsOld
                                    · simp only [m', sess, Hop4Meta.findInitTag, List.find?_cons, beq_self_eq_true, Option.bind_some, Option.some.injEq] at ht
                                      subst ht; exact hTagIn'
                                    · have hEq : m'.findInitTag s.sid = dst.hmeta.findInitTag s.sid := by
                                        unfold Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hsOld)]
                                      exact hTagsSub t (hInv.initTagsIn s hsOld t (hEq.symm.trans ht)),
                                  respTagsIn := fun r hr t ht => hTagsSub t (hInv.respTagsIn r hr t ht),
                                  randKeysMem := fun pk => by
                                    dsimp only [dst', st', randKeys']
                                    cases hIn : dst.randKeys.any (· == pKeys) with
                                    | true =>
                                        have hPKM : pKeys ∈ dst.randKeys := by
                                          rcases List.any_eq_true.mp hIn with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                        simp only [↓reduceIte, hInv.randKeysMem]
                                        constructor
                                        · rintro (⟨s, hs, h⟩ | hR)
                                          · exact Or.inl ⟨s, List.mem_cons_of_mem _ hs, h⟩
                                          · exact Or.inr hR
                                        · rintro (⟨s, hs, h⟩ | hR)
                                          · rcases List.mem_cons.mp hs with rfl | hs'
                                            · exact (hInv.randKeysMem pk).mp (h ▸ hPKM)
                                            · exact Or.inl ⟨s, hs', h⟩
                                          · exact Or.inr hR
                                    | false =>
                                        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, hInv.randKeysMem]
                                        constructor
                                        · rintro (rfl | ⟨s, hs, h⟩ | hR)
                                          · exact Or.inl ⟨sess, Or.inl rfl, rfl⟩
                                          · exact Or.inl ⟨s, Or.inr hs, h⟩
                                          · exact Or.inr hR
                                        · rintro (⟨s, hs, h⟩ | hR)
                                          · rcases hs with rfl | hs'
                                            · exact Or.inl h.symm
                                            · exact Or.inr (Or.inl ⟨s, hs', h⟩)
                                          · exact Or.inr (Or.inr hR),
                                  leakWf := fun p hp => by
                                    obtain ⟨h1, h2⟩ := hLeakWf' p hp
                                    refine ⟨h1, ?_⟩
                                    rcases h2 with hOld | ⟨hTEq, hUnf⟩
                                    · rcases (hInv.leakWf p hOld).2 with ⟨s, hs, hT, hB⟩ | hR
                                      · left; exact ⟨s, List.mem_cons_of_mem _ hs, by
                                          unfold Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hs)]; exact hT, hB⟩
                                      · exact Or.inr hR
                                    · left; exact ⟨sess, List.mem_cons_self, by
                                        unfold Hop4Meta.findInitTag; simp [m', sess, hTEq], Or.inr hUnf⟩,
                                  testRealWf := fun p hp => by
                                    obtain ⟨h1, h2⟩ := hInv.testRealWf p hp
                                    refine ⟨hTagsSub p.1 h1, ?_⟩
                                    rcases h2 with ⟨s, hs, hTe, hT⟩ | hR
                                    · left; exact ⟨s, List.mem_cons_of_mem _ hs, hTe, by
                                        unfold Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hs)]; exact hT⟩
                                    · exact Or.inr hR,
                                  testRandWf := fun p hp => by
                                    rcases hInv.testRandWf p hp with ⟨s, hs, hTe, hPK⟩ | hR
                                    · exact Or.inl ⟨s, List.mem_cons_of_mem _ hs, hTe, hPK⟩
                                    · exact Or.inr hR,
                                  testedSync := ⟨fun s hs hTe => by
                                    rcases List.mem_cons.mp hs with rfl | hsOld
                                    · simp [sess] at hTe
                                    · obtain ⟨t, dk, hT, h1, h2⟩ := hInv.testedSync.1 s hsOld hTe
                                      exact ⟨t, dk, by
                                        unfold Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hsOld)]; exact hT, h1, h2⟩,
                                    hInv.testedSync.2⟩ }
                              -- Now handle the 2 `activeFindHonestPrin` branches (`some _` = no leak, `none` = leak)!
                              have hRandComm :
                                  ∀ (knownLeak' : List (ActiveTag × DRKey))
                                    (hLeakWf' : ∀ p ∈ knownLeak', p.1 ∈ prfTags' ∧
                                      (p ∈ dst.knownLeak ∨
                                        (tag = p.1 ∧ activeIsHonestUncorrupted dst.stBase.principals (P.pow8 bu.ikB) = false)))
                                    (pm' : List (ActiveTag × DRKey)) (resp : KeyIndResponse)
                                    (hDkEq : match activeFindHonestPrin dst.stBase.principals (P.pow8 bu.ikB) with
                                      | none => resp = .initUnfreshResp (lookupKey pm' tag) hdr
                                      | some _ => resp = .hdrResp hdr)
                                    (hPm'I : ∀ s ∈ dst.stBase.sessions, ∀ rm,
                                      assembleInit m' pm' rm s = assembleInit dst.hmeta pm' rm s),
                                    let dst' := { dst with
                                      stBase := st', hmeta := m', prfTags := prfTags',
                                      randKeys := randKeys', knownLeak := knownLeak' }
                                    (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                      (match (dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm)).find? fun r => pKeys == r.pKeys with
                                       | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                        contRich resp
                                          { dst.stBase with
                                            secb := secb,
                                            sessions := { sess with drKeyReal := lookupKey pm' tag, drKeyRand := drk } ::
                                              dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm),
                                            respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm),
                                            sendCnt := dst.stBase.sendCnt + 1,
                                            prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } m') =ᵈ
                                      (fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                        contRich resp (assembleState secb pm' rm' dst').1 m') := by
                                intro knownLeak' hLeakWf' pm' resp _ hPm'I
                                dsimp only
                                have hRKEq : randKnown secb { dst with
                                    stBase := st', hmeta := m', prfTags := prfTags',
                                    randKeys := randKeys', knownLeak := knownLeak' } = randKnown secb dst := by
                                  cases secb <;> rfl
                                rw [hRKEq]
                                cases hInRK : dst.randKeys.any (· == pKeys) with
                                | true =>
                                    simp only [randKeys', hInRK, ↓reduceIte]
                                    have hPKM : pKeys ∈ dst.randKeys := by
                                      rcases List.any_eq_true.mp hInRK with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                    have hExR : ∃ r0 ∈ dst.stBase.respSessions, r0.pKeys = pKeys := by
                                      rcases (hInv.randKeysMem pKeys).mp hPKM with ⟨s0, hs0, hEqPK⟩ | hR
                                      · exfalso
                                        have hNoDh2' : m'.badDh2 = false := by
                                          unfold isDeadRich at hD'; cases h : m'.badDh2 <;> simp [h] at hD' ⊢
                                        obtain ⟨pm0, rm0, hpm0, hrm0, hR0⟩ := hInv.baseRich
                                        rcases hR0.initWf _ (List.mem_map_of_mem hs0) with
                                          ⟨_, ikB0, _, _, _, hM0, _, hBase0, _, _, hIk0Len, hIk0P8, ⟨skB, hSkBLen, hSkBP8⟩, _⟩
                                        have hIkBLen : bu.ikB.length = 32 := by
                                          have hPreF := Bool.eq_false_iff.mpr hPre
                                          simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hPreF
                                          tauto
                                        have hDh2Eq : P.x25519 s0.ekASk ikB0 = dh2 := by
                                          simp only [assembleInit] at hBase0
                                          have h1 : P.x25519 s0.ekASk ikB0 = P.x25519 skB pKeys.ekAPk := by
                                            rw [hP.x25519_pow8_congr s0.ekASk ikB0 (P.x25519Base skB) hIk0Len (hP.x25519Base_len skB)
                                              (hIk0P8.symm.trans hSkBP8), hP.x25519_comm, ← hBase0, hEqPK]
                                          have h2 : dh2 = P.x25519 skB pKeys.ekAPk := by
                                            have hP8B : P.pow8 bu.ikB = P.pow8 (P.x25519Base skB) :=
                                              (congrArg ActivePKeys.peerIkP8 hEqPK).symm.trans hSkBP8
                                            dsimp only [dh2, pKeys]
                                            rw [hP.x25519_pow8_congr ekASk bu.ikB (P.x25519Base skB) hIkBLen (hP.x25519Base_len skB) hP8B,
                                              hP.x25519_comm]
                                          exact h1.trans h2.symm
                                        have hDupT : (dst.hmeta.initMeta.any fun x => x.2.1 == dh2) = true :=
                                          List.any_eq_true.mpr ⟨_, hM0, beq_iff_eq.mpr hDh2Eq⟩
                                        simp [m', hDupT] at hNoDh2'
                                      · exact hR
                                    rcases hExR with ⟨r0, hr0, hR0PK⟩
                                    cases hFR : dst.stBase.respSessions.find? fun r => pKeys == r.pKeys with
                                    | none => exact absurd (beq_iff_eq.mpr hR0PK.symm) (by simpa using List.find?_eq_none.mp hFR r0 hr0)
                                    | some rHit =>
                                        have hRHitPK : pKeys = rHit.pKeys := by simpa using List.find?_some hFR
                                        refine evalDistEq_bind_right_of_mem_support _ fun rm _ => ?_
                                        rw [find?_map_assembleResp_pKeys, hFR]
                                        simp only [Option.map_some, pure_bind, assembleResp, ← hRHitPK,
                                          assembleState, st', m', sess, List.map_cons, assembleInit,
                                          Hop4Meta.findInitTag, List.find?_cons, beq_self_eq_true]
                                        have hMapI : dst.stBase.sessions.map (assembleInit { dst.hmeta with
                                              initMeta := (sid, dh2, some tag) :: dst.hmeta.initMeta,
                                              badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == dh2 } pm' rm) =
                                            dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm) :=
                                          List.map_congr_left fun s hs => by
                                            unfold assembleInit Hop4Meta.findInitTag; simp [beq_false_of_ne (hSidNotIn s hs)]
                                        rw [hMapI]; rfl
                                | false =>
                                    simp only [randKeys', hInRK, Bool.false_eq_true, ↓reduceIte]
                                    have hPKNm : pKeys ∉ dst.randKeys := fun hM => by
                                      have hA : (dst.randKeys.any (· == pKeys)) = true :=
                                        List.any_eq_true.mpr ⟨pKeys, hM, beq_self_eq_true pKeys⟩
                                      rw [hInRK] at hA; cases hA
                                    have hFR : dst.stBase.respSessions.find? (fun r => pKeys == r.pKeys) = none := by
                                      rw [List.find?_eq_none]; intro r hr; simp only [beq_iff_eq]; intro hEq
                                      exact hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
                                    have hNoI : ∀ s ∈ dst.stBase.sessions, pKeys ≠ s.pKeys := fun s hs hEq =>
                                      hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inl ⟨s, hs, hEq.symm⟩))
                                    have hNoR : ∀ r ∈ dst.stBase.respSessions, pKeys ≠ r.pKeys := fun r hr hEq =>
                                      hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
                                    have hL :
                                        (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                          (match (dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm)).find? fun r => pKeys == r.pKeys with
                                           | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                            contRich resp { dst.stBase with
                                              secb := secb,
                                              sessions := { sess with drKeyReal := lookupKey pm' tag, drKeyRand := drk } ::
                                                dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm),
                                              respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm),
                                              sendCnt := dst.stBase.sendCnt + 1,
                                              prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } m') =
                                        ((fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                          sampleDRKey96 >>= fun drk => pure ((pKeys, drk) :: rm)) >>= fun rm' =>
                                            contRich resp (assembleState secb pm' rm' { dst with
                                              stBase := st', hmeta := m', prfTags := prfTags',
                                              randKeys := pKeys :: dst.randKeys, knownLeak := knownLeak' }).1 m') := by
                                      simp only [bind_assoc, pure_bind]
                                      refine bind_congr fun rm => ?_
                                      rw [find?_map_assembleResp_pKeys, hFR]
                                      simp only [Option.map_none]
                                      refine bind_congr fun drk => ?_
                                      have hFst : m'.findInitTag sess.sid = some tag := by
                                        simp [m', sess, Hop4Meta.findInitTag]
                                      have hMapResp : assembleResp m' = assembleResp dst.hmeta := rfl
                                      have hLk : lookupKey ((pKeys, drk) :: rm) sess.pKeys = drk :=
                                        lookupKey_cons_self rm pKeys drk
                                      simp only [assembleState, st', List.map_cons, assembleInit,
                                        hFst, hMapResp, hLk]
                                      have hMapM' : dst.stBase.sessions.map (assembleInit m' pm' ((pKeys, drk) :: rm)) =
                                          dst.stBase.sessions.map (assembleInit dst.hmeta pm' ((pKeys, drk) :: rm)) :=
                                        map_assembleInit_cons_meta_dh2 pm' ((pKeys, drk) :: rm) dst.stBase.sessions hSidNotIn
                                      rw [hMapM',
                                        map_assembleInit_cons_rand dst.hmeta pKeys drk pm' rm dst.stBase.sessions hNoI,
                                        map_assembleResp_cons_rand dst.hmeta pKeys drk pm' rm dst.stBase.respSessions hNoR]
                                    rw [hL]
                                    exact (fillList_cons_fresh (randKnown secb dst) pKeys dst.randKeys
                                      (hRandNotKnown pKeys hPKNm)).symm.bind_left _
                              -- Now branch on `activeFindHonestPrin`!
                              cases hFH : activeFindHonestPrin dst.stBase.principals (P.pow8 bu.ikB) with
                              | some _ =>
                                  dsimp only
                                  simp only [StateT.run_pure, pure_bind]
                                  let dst' := { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' }
                                  have hInv' : DefInv P M_send dst' :=
                                    hStepRichEval dst.knownLeak (fun p hp => ⟨hTagsSub p.1 (hInv.leakWf p hp).1, Or.inl hp⟩)
                                  cases hInT : dst.prfTags.any (· == tag) with
                                  | true =>
                                      have hTM : tag ∈ dst.prfTags := by
                                        rcases List.any_eq_true.mp hInT with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                      refine (evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_).trans
                                        (by
                                          have hEqF : (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                              fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                                contRich (.hdrResp hdr) (assembleState secb pm rm' dst').1 m') =
                                              (fill secb dst' >>= fun (st0, m0) => contRich (.hdrResp hdr) st0 m0) := by
                                            unfold fill; simp only [dst', prfTags', hInT, ↓reduceIte, bind_assoc, pure_bind]; rfl
                                          rw [hEqF]
                                          simpa only [dst', prfTags', hInT, ↓reduceIte] using hCont (.hdrResp hdr) dst' hD' hInv')
                                      have hSl : ∀ rm, (richEvalSlot { dst.stBase with
                                          secb := secb,
                                          sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                          respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                          prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta =
                                          pure ((lookupKey pm tag, pm.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta) := by
                                        intro rm; unfold richEvalSlot
                                        rw [activeFindPrfCache_of_fillList_mem hpm hTM]; rfl
                                      dsimp only [tag, dh1, dh2, dh3, dh4?] at hSl
                                      simp only [hSl, pure_bind]
                                      exact hRandComm dst.knownLeak (fun p hp => ⟨hTagsSub p.1 (hInv.leakWf p hp).1, Or.inl hp⟩)
                                        pm (.hdrResp hdr) (by simp [hFH])
                                        (fun s hs rm => by unfold assembleInit Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hs)])
                                  | false =>
                                      have hTNm : tag ∉ dst.prfTags := fun hM => by
                                        have hA : (dst.prfTags.any (· == tag)) = true :=
                                          List.any_eq_true.mpr ⟨tag, hM, beq_self_eq_true tag⟩
                                        rw [hInT] at hA; cases hA
                                      have hNoTI : ∀ s ∈ dst.stBase.sessions, ∀ t', dst.hmeta.findInitTag s.sid = some t' → tag ≠ t' :=
                                        fun s hs t' hF hEq => hTNm (hEq ▸ hInv.initTagsIn s hs t' hF)
                                      have hNoTR : ∀ r ∈ dst.stBase.respSessions, ∀ t', dst.hmeta.findRespTag r.sid = some t' → tag ≠ t' :=
                                        fun r hr t' hF hEq => hTNm (hEq ▸ hInv.respTagsIn r hr t' hF)
                                      have hStepSwap :
                                          (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                            fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                              (richEvalSlot { dst.stBase with
                                                  secb := secb,
                                                  sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                  respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                  prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                                fun ((dk, cache'), m0) =>
                                                  (match (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).find? fun r => pKeys == r.pKeys with
                                                   | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                                    contRich (.hdrResp hdr)
                                                      { dst.stBase with
                                                        secb := secb,
                                                        sessions := { sess with drKeyReal := dk, drKeyRand := drk } ::
                                                          dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                        respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                        sendCnt := dst.stBase.sendCnt + 1,
                                                        prfCache := cache' }
                                                      { m0 with
                                                        initMeta := (sid, dh2, some tag) :: m0.initMeta,
                                                        badDh2 := m0.badDh2 || m0.initMeta.any fun x => x.2.1 == dh2 }) =ᵈ
                                          ((fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                            sampleDRKey96 >>= fun dk => pure ((tag, dk) :: pm)) >>= fun pm' =>
                                            fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                              contRich (.hdrResp hdr) (assembleState secb pm' rm' dst').1 m') := by
                                        simp only [bind_assoc, pure_bind]
                                        refine evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_
                                        have hSl : ∀ rm, (richEvalSlot { dst.stBase with
                                            secb := secb,
                                            sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                            respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                            prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta =
                                            (sampleDRKey96 >>= fun dk =>
                                              pure ((dk, ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta)) := by
                                          intro rm; unfold richEvalSlot
                                          rw [activeFindPrfCache_of_fillList_not_mem hpm hTNm]; rfl
                                        simp only [hSl, bind_assoc, pure_bind]
                                        refine (evalDistEq_bind_bind_swap (fillList (randKnown secb dst) dst.randKeys) sampleDRKey96 _).trans ?_
                                        refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                                        have hConsEq :
                                            (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                              (match (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).find? fun r => pKeys == r.pKeys with
                                               | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                                contRich (.hdrResp hdr)
                                                  { dst.stBase with
                                                    secb := secb,
                                                    sessions := { sess with drKeyReal := dk, drKeyRand := drk } ::
                                                      dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                    respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                    sendCnt := dst.stBase.sendCnt + 1,
                                                    prfCache := ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2)) } m') =
                                            (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                              (match (dst.stBase.respSessions.map (assembleResp dst.hmeta ((tag, dk) :: pm) rm)).find? fun r => pKeys == r.pKeys with
                                               | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                                contRich (.hdrResp hdr)
                                                  { dst.stBase with
                                                    secb := secb,
                                                    sessions := { sess with drKeyReal := lookupKey ((tag, dk) :: pm) tag, drKeyRand := drk } ::
                                                      dst.stBase.sessions.map (assembleInit dst.hmeta ((tag, dk) :: pm) rm),
                                                    respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta ((tag, dk) :: pm) rm),
                                                    sendCnt := dst.stBase.sendCnt + 1,
                                                    prfCache := ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2)) } m') := by
                                          refine bind_congr fun rm => ?_
                                          rw [lookupKey_cons_self,
                                            map_assembleInit_cons_prf dst.hmeta tag dk pm rm dst.stBase.sessions hNoTI,
                                            map_assembleResp_cons_prf dst.hmeta tag dk pm rm dst.stBase.respSessions hNoTR]
                                        rw [hConsEq]
                                        exact hRandComm dst.knownLeak (fun p hp => ⟨hTagsSub p.1 (hInv.leakWf p hp).1, Or.inl hp⟩)
                                          ((tag, dk) :: pm) (.hdrResp hdr) (by simp [hFH])
                                          (fun s hs rm => by unfold assembleInit Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hs)])
                                      refine hStepSwap.trans ?_
                                      refine ((fillList_cons_fresh (prfKnown secb dst) tag dst.prfTags
                                        (hPrfNotKnown tag hTNm)).symm.bind_left _).trans ?_
                                      have hEqF : (fillList (prfKnown secb dst) (tag :: dst.prfTags) >>= fun pm' =>
                                          fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                            contRich (.hdrResp hdr) (assembleState secb pm' rm' dst').1 m') =
                                          (fill secb dst' >>= fun (st0, m0) => contRich (.hdrResp hdr) st0 m0) := by
                                        unfold fill; simp only [dst', prfTags', hInT, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]; rfl
                                      rw [hEqF]
                                      simpa only [dst', prfTags', hInT, Bool.false_eq_true, ↓reduceIte] using
                                        hCont (.hdrResp hdr) dst' hD' hInv'
                              | none =>
                                  -- Leaks `drKeyReal` via `.initUnfreshResp dk hdr`! Here `sess.fresh = false`!
                                  have hUnf : activeIsHonestUncorrupted dst.stBase.principals (P.pow8 bu.ikB) = false := by
                                    unfold activeIsHonestUncorrupted; rw [hFH]
                                  dsimp only
                                  simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
                                  cases hKL : dst.knownLeak.find? fun p => p.1 == tag with
                                  | some pL =>
                                      rcases pL with ⟨tL, dkL⟩
                                      have htLEq : tL = tag := by simpa using List.find?_some hKL
                                      subst tL
                                      have hTM : tag ∈ dst.prfTags := (hInv.leakWf (tag, dkL) (List.mem_of_find?_eq_some hKL)).1
                                      have hInT : (dst.prfTags.any (· == tag)) = true :=
                                        List.any_eq_true.mpr ⟨tag, hTM, beq_self_eq_true tag⟩
                                      have hPrfKHit : (prfKnown secb dst).find? (fun p => p.1 == tag) = some (tag, dkL) := by
                                        unfold prfKnown; cases secb
                                        · exact hKL
                                        · exact find?_append_eq_of_left_some hKL
                                      let dst' := { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' }
                                      have hInv' : DefInv P M_send dst' :=
                                        hStepRichEval dst.knownLeak (fun p hp => ⟨hTagsSub p.1 (hInv.leakWf p hp).1, Or.inl hp⟩)
                                      have hStepKL :
                                          (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                            fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                              (richEvalSlot { dst.stBase with
                                                  secb := secb,
                                                  sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                  respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                  prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                                fun ((dk, cache'), m0) =>
                                                  (match (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).find? fun r => pKeys == r.pKeys with
                                                   | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                                    contRich (.initUnfreshResp dk hdr)
                                                      { dst.stBase with
                                                        secb := secb,
                                                        sessions := { sess with drKeyReal := dk, drKeyRand := drk } ::
                                                          dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                        respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                        sendCnt := dst.stBase.sendCnt + 1, prfCache := cache' }
                                                      { m0 with
                                                        initMeta := (sid, dh2, some tag) :: m0.initMeta,
                                                        badDh2 := m0.badDh2 || m0.initMeta.any fun x => x.2.1 == dh2 }) =ᵈ
                                          (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                            fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                              contRich (.initUnfreshResp dkL hdr) (assembleState secb pm rm' dst').1 m') := by
                                        refine evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_
                                        have hLk : lookupKey pm tag = dkL :=
                                          lookupKey_of_find?_some (fillList_find?_of_known hpm hTM hPrfKHit)
                                        have hSl : ∀ rm, (richEvalSlot { dst.stBase with
                                            secb := secb,
                                            sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                            respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                            prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta =
                                            pure ((lookupKey pm tag, pm.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta) := by
                                          intro rm; unfold richEvalSlot
                                          rw [activeFindPrfCache_of_fillList_mem hpm hTM]; rfl
                                        simp only [hSl, pure_bind, hLk]
                                        have hRC := hRandComm dst.knownLeak (fun p hp => ⟨hTagsSub p.1 (hInv.leakWf p hp).1, Or.inl hp⟩)
                                          pm (.initUnfreshResp dkL hdr) (by simp [hFH, hLk])
                                          (fun s hs rm => by unfold assembleInit Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hs)])
                                        simpa only [hLk] using hRC
                                      refine hStepKL.trans ?_
                                      have hEqF : (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                          fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                            contRich (.initUnfreshResp dkL hdr) (assembleState secb pm rm' dst').1 m') =
                                          (fill secb dst' >>= fun (st0, m0) => contRich (.initUnfreshResp dkL hdr) st0 m0) := by
                                        unfold fill; simp only [dst', prfTags', hInT, ↓reduceIte, bind_assoc, pure_bind]; rfl
                                      rw [hEqF]
                                      simp only [pure_bind]
                                      exact hCont (.initUnfreshResp dkL hdr) dst' hD' hInv'
                                  | none =>
                                      dsimp only
                                      simp only [bind_assoc, pure_bind]
                                      -- `tag` is NOT in `knownLeak`; since post-state `st', m'` is ALIVE (`hD' = false`),
                                      -- `tag` is NOT in `knownTestReal` either!
                                      have hNotTR : dst.knownTestReal.find? (fun p => p.1 == tag) = none := by
                                        rw [List.find?_eq_none]
                                        rintro ⟨pt, pdk⟩ hp; simp only [beq_iff_eq]; intro hEq
                                        subst hEq
                                        have hTInfo := (hInv.testRealWf (tag, pdk) hp).2
                                        -- In `st', m'`, `sess` has `findInitTag = some tag` and `fresh = false`!
                                        unfold isDeadRich at hD'
                                        simp only [Bool.or_eq_false_iff, List.any_eq_false] at hD'
                                        rcases hTInfo with ⟨sT, hsT, hTestST, hTagST⟩ | ⟨rT, hrT, hTestRT, hTagRT⟩
                                        · -- `sT` and `sess` share `tag`, hence share `dh2`, contradicting `m'.badDh2 = false`!
                                          have hInv0 := hStepRichEval dst.knownLeak (fun p hp => ⟨hTagsSub p.1 (hInv.leakWf p hp).1, Or.inl hp⟩)
                                          obtain ⟨pm0, rm0, _, _, hR'⟩ := hInv0.baseRich
                                          have hNoDh2' : m'.badDh2 = false := hD'.1.1.2
                                          have hTagST' : m'.findInitTag sT.sid = some tag := by
                                            unfold Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn sT hsT)]; exact hTagST
                                          have hTagSess' : m'.findInitTag sid = some tag := by
                                            unfold Hop4Meta.findInitTag; simp [m']
                                          have hEqS := init_tag_inj hR' hNoDh2'
                                            (List.mem_cons_of_mem _ (List.mem_map_of_mem hsT))
                                            List.mem_cons_self hTagST' hTagSess'
                                          exact hSidNotIn sT hsT (congrArg ActiveInitSess.sid hEqS).symm
                                        · have hKill := Bool.eq_false_iff.mpr (hD'.2 rT hrT)
                                          simp only [hTestRT, Bool.true_and, Bool.or_eq_false_iff, List.any_eq_false] at hKill
                                          have hK2 := Bool.eq_false_iff.mpr (hKill.2 sess List.mem_cons_self)
                                          have hRespT : m'.findRespTag rT.sid = dst.hmeta.findRespTag rT.sid := rfl
                                          rw [hRespT, hTagRT] at hK2
                                          simp [m', Hop4Meta.findInitTag, sess, hUnf] at hK2
                                      have hPrfKNone : (prfKnown secb dst).find? (fun p => p.1 == tag) = none := by
                                        unfold prfKnown; cases secb
                                        · simp only [Bool.false_eq_true, ↓reduceIte, hKL]
                                        · simp only [↓reduceIte, find?_append_eq_of_left_none hKL, hNotTR]
                                      have hConsKnown : ∀ dk, (tag, dk) :: prfKnown secb dst =
                                          prfKnown secb { dst with
                                            stBase := st', hmeta := m', prfTags := prfTags',
                                            randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak } := by
                                        intro dk; unfold prfKnown; cases secb <;> rfl
                                      cases hInT : dst.prfTags.any (· == tag) with
                                      | true =>
                                          have hTM : tag ∈ dst.prfTags := by
                                            rcases List.any_eq_true.mp hInT with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                          have hPull :
                                              (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                  (richEvalSlot { dst.stBase with
                                                      secb := secb,
                                                      sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                      respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                      prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                                    fun ((dk, cache'), m0) =>
                                                      (match (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).find? fun r => pKeys == r.pKeys with
                                                       | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                                        contRich (.initUnfreshResp dk hdr)
                                                          { dst.stBase with
                                                            secb := secb,
                                                            sessions := { sess with drKeyReal := dk, drKeyRand := drk } ::
                                                              dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                            respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                            sendCnt := dst.stBase.sendCnt + 1, prfCache := cache' }
                                                          { m0 with
                                                            initMeta := (sid, dh2, some tag) :: m0.initMeta,
                                                            badDh2 := m0.badDh2 || m0.initMeta.any fun x => x.2.1 == dh2 }) =ᵈ
                                              ((fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                pure (lookupKey pm tag, pm)) >>= fun (dk, pm) =>
                                                fillList (randKnown secb { dst with
                                                  stBase := st', hmeta := m', prfTags := prfTags',
                                                  randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }) randKeys' >>= fun rm' =>
                                                  contRich (.initUnfreshResp dk hdr)
                                                    (assembleState secb pm rm' { dst with
                                                      stBase := st', hmeta := m', prfTags := prfTags',
                                                      randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }).1 m') := by
                                            simp only [bind_assoc, pure_bind]
                                            refine evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_
                                            have hSl : ∀ rm, (richEvalSlot { dst.stBase with
                                                secb := secb,
                                                sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta =
                                                pure ((lookupKey pm tag, pm.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta) := by
                                              intro rm; unfold richEvalSlot
                                              rw [activeFindPrfCache_of_fillList_mem hpm hTM]; rfl
                                            simp only [hSl, pure_bind]
                                            exact hRandComm ((tag, lookupKey pm tag) :: dst.knownLeak)
                                              (fun p hp => by
                                                rcases List.mem_cons.mp hp with rfl | hOld
                                                · exact ⟨hTagIn', Or.inr ⟨rfl, hUnf⟩⟩
                                                · exact ⟨hTagsSub p.1 (hInv.leakWf p hOld).1, Or.inl hOld⟩)
                                              pm (.initUnfreshResp (lookupKey pm tag) hdr) (by simp [hFH])
                                              (fun s hs rm => by unfold assembleInit Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hs)])
                                          refine hPull.trans ?_
                                          refine ((fillList_update_known (prfKnown secb dst) dst.prfTags
                                            hInv.prfTagsNd tag hTM hPrfKNone).bind_left _).trans ?_
                                          simp only [bind_assoc, pure_bind]
                                          refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                                          let dst' := { dst with
                                            stBase := st', hmeta := m', prfTags := prfTags',
                                            randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }
                                          have hInv' : DefInv P M_send dst' :=
                                            hStepRichEval ((tag, dk) :: dst.knownLeak) fun p hp => by
                                              rcases List.mem_cons.mp hp with rfl | hOld
                                              · exact ⟨hTagIn', Or.inr ⟨rfl, hUnf⟩⟩
                                              · exact ⟨hTagsSub p.1 (hInv.leakWf p hOld).1, Or.inl hOld⟩
                                          have hEqF : (fillList ((tag, dk) :: prfKnown secb dst) dst.prfTags >>= fun pm =>
                                              fillList (randKnown secb dst') randKeys' >>= fun rm' =>
                                                contRich (.initUnfreshResp dk hdr) (assembleState secb pm rm' dst').1 m') =
                                              (fill secb dst' >>= fun (st0, m0) => contRich (.initUnfreshResp dk hdr) st0 m0) := by
                                            unfold fill; rw [hConsKnown dk]; simp only [dst', prfTags', hInT, ↓reduceIte, bind_assoc, pure_bind]; rfl
                                          rw [hEqF]
                                          simpa only [dst', prfTags', hInT, ↓reduceIte] using hCont (.initUnfreshResp dk hdr) dst' hD' hInv'
                                      | false =>
                                          have hTNm : tag ∉ dst.prfTags := fun hM => by
                                            have hA : (dst.prfTags.any (· == tag)) = true :=
                                              List.any_eq_true.mpr ⟨tag, hM, beq_self_eq_true tag⟩
                                            rw [hInT] at hA; cases hA
                                          have hNoTI : ∀ s ∈ dst.stBase.sessions, ∀ t', dst.hmeta.findInitTag s.sid = some t' → tag ≠ t' :=
                                            fun s hs t' hF hEq => hTNm (hEq ▸ hInv.initTagsIn s hs t' hF)
                                          have hNoTR : ∀ r ∈ dst.stBase.respSessions, ∀ t', dst.hmeta.findRespTag r.sid = some t' → tag ≠ t' :=
                                            fun r hr t' hF hEq => hTNm (hEq ▸ hInv.respTagsIn r hr t' hF)
                                          have hSwap1 :
                                              (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                  (richEvalSlot { dst.stBase with
                                                      secb := secb,
                                                      sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                      respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                      prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                                    fun ((dk, cache'), m0) =>
                                                      (match (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).find? fun r => pKeys == r.pKeys with
                                                       | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                                        contRich (.initUnfreshResp dk hdr)
                                                          { dst.stBase with
                                                            secb := secb,
                                                            sessions := { sess with drKeyReal := dk, drKeyRand := drk } ::
                                                              dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                            respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                            sendCnt := dst.stBase.sendCnt + 1, prfCache := cache' }
                                                          { m0 with
                                                            initMeta := (sid, dh2, some tag) :: m0.initMeta,
                                                            badDh2 := m0.badDh2 || m0.initMeta.any fun x => x.2.1 == dh2 }) =ᵈ
                                              (sampleDRKey96 >>= fun dk =>
                                                (fillList (prfKnown secb dst) dst.prfTags >>= fun pm => pure ((tag, dk) :: pm)) >>= fun pm' =>
                                                  fillList (randKnown secb { dst with
                                                    stBase := st', hmeta := m', prfTags := prfTags',
                                                    randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }) randKeys' >>= fun rm' =>
                                                    contRich (.initUnfreshResp dk hdr)
                                                      (assembleState secb pm' rm' { dst with
                                                        stBase := st', hmeta := m', prfTags := prfTags',
                                                        randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }).1 m') := by
                                            have hInner : ∀ pm ∈ support (fillList (prfKnown secb dst) dst.prfTags),
                                                (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                  (richEvalSlot { dst.stBase with
                                                      secb := secb,
                                                      sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                      respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                      prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                                    fun ((dk, cache'), m0) =>
                                                      (match (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).find? fun r => pKeys == r.pKeys with
                                                       | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                                        contRich (.initUnfreshResp dk hdr)
                                                          { dst.stBase with
                                                            secb := secb,
                                                            sessions := { sess with drKeyReal := dk, drKeyRand := drk } ::
                                                              dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                            respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                            sendCnt := dst.stBase.sendCnt + 1, prfCache := cache' }
                                                          { m0 with
                                                            initMeta := (sid, dh2, some tag) :: m0.initMeta,
                                                            badDh2 := m0.badDh2 || m0.initMeta.any fun x => x.2.1 == dh2 }) =ᵈ
                                                (sampleDRKey96 >>= fun dk =>
                                                  fillList (randKnown secb { dst with
                                                    stBase := st', hmeta := m', prfTags := prfTags',
                                                    randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }) randKeys' >>= fun rm' =>
                                                    contRich (.initUnfreshResp dk hdr)
                                                      (assembleState secb ((tag, dk) :: pm) rm' { dst with
                                                        stBase := st', hmeta := m', prfTags := prfTags',
                                                        randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }).1 m') := by
                                              intro pm hpm
                                              have hSl : ∀ rm, (richEvalSlot { dst.stBase with
                                                  secb := secb,
                                                  sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                  respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                  prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta =
                                                  (sampleDRKey96 >>= fun dk =>
                                                    pure ((dk, ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta)) := by
                                                intro rm; unfold richEvalSlot
                                                rw [activeFindPrfCache_of_fillList_not_mem hpm hTNm]; rfl
                                              simp only [hSl, bind_assoc, pure_bind]
                                              refine (evalDistEq_bind_bind_swap (fillList (randKnown secb dst) dst.randKeys) sampleDRKey96 _).trans ?_
                                              refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                                              have hConsEq :
                                                  (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                    (match (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).find? fun r => pKeys == r.pKeys with
                                                     | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                                      contRich (.initUnfreshResp dk hdr)
                                                        { dst.stBase with
                                                          secb := secb,
                                                          sessions := { sess with drKeyReal := dk, drKeyRand := drk } ::
                                                            dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                          respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                          sendCnt := dst.stBase.sendCnt + 1,
                                                          prfCache := ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2)) } m') =
                                                  (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                    (match (dst.stBase.respSessions.map (assembleResp dst.hmeta ((tag, dk) :: pm) rm)).find? fun r => pKeys == r.pKeys with
                                                     | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                                      contRich (.initUnfreshResp dk hdr)
                                                        { dst.stBase with
                                                          secb := secb,
                                                          sessions := { sess with drKeyReal := lookupKey ((tag, dk) :: pm) tag, drKeyRand := drk } ::
                                                            dst.stBase.sessions.map (assembleInit dst.hmeta ((tag, dk) :: pm) rm),
                                                          respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta ((tag, dk) :: pm) rm),
                                                          sendCnt := dst.stBase.sendCnt + 1,
                                                          prfCache := ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2)) } m') := by
                                                refine bind_congr fun rm => ?_
                                                rw [lookupKey_cons_self,
                                                  map_assembleInit_cons_prf dst.hmeta tag dk pm rm dst.stBase.sessions hNoTI,
                                                  map_assembleResp_cons_prf dst.hmeta tag dk pm rm dst.stBase.respSessions hNoTR]
                                              rw [hConsEq]
                                              exact hRandComm ((tag, dk) :: dst.knownLeak)
                                                (fun p hp => by
                                                  rcases List.mem_cons.mp hp with rfl | hOld
                                                  · exact ⟨hTagIn', Or.inr ⟨rfl, hUnf⟩⟩
                                                  · exact ⟨hTagsSub p.1 (hInv.leakWf p hOld).1, Or.inl hOld⟩)
                                                ((tag, dk) :: pm) (.initUnfreshResp dk hdr)
                                                (by simp [hFH, lookupKey_cons_self])
                                                (fun s hs rm => by unfold assembleInit Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn s hs)])
                                            refine (evalDistEq_bind_right_of_mem_support _ hInner).trans ?_
                                            refine (evalDistEq_bind_bind_swap (fillList (prfKnown secb dst) dst.prfTags) sampleDRKey96 _).trans ?_
                                            simp only [bind_assoc, pure_bind]; rfl
                                          refine hSwap1.trans ?_
                                          refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                                          refine ((fillList_cons_known (prfKnown secb dst) tag dk dst.prfTags hTNm).symm.bind_left _).trans ?_
                                          let dst' := { dst with
                                            stBase := st', hmeta := m', prfTags := prfTags',
                                            randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }
                                          have hInv' : DefInv P M_send dst' :=
                                            hStepRichEval ((tag, dk) :: dst.knownLeak) fun p hp => by
                                              rcases List.mem_cons.mp hp with rfl | hOld
                                              · exact ⟨hTagIn', Or.inr ⟨rfl, hUnf⟩⟩
                                              · exact ⟨hTagsSub p.1 (hInv.leakWf p hOld).1, Or.inl hOld⟩
                                          have hEqF : (fillList ((tag, dk) :: prfKnown secb dst) (tag :: dst.prfTags) >>= fun pm' =>
                                              fillList (randKnown secb dst') randKeys' >>= fun rm' =>
                                                contRich (.initUnfreshResp dk hdr) (assembleState secb pm' rm' dst').1 m') =
                                              (fill secb dst' >>= fun (st0, m0) => contRich (.initUnfreshResp dk hdr) st0 m0) := by
                                            unfold fill; rw [hConsKnown dk]; simp only [dst', prfTags', hInT, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]; rfl
                                          rw [hEqF]
                                          simpa only [dst', prfTags', hInT, Bool.false_eq_true, ↓reduceIte] using hCont (.initUnfreshResp dk hdr) dst' hD' hInv'
  -- Helper for `acceptOPK` / `acceptNoOPK`
  have hAccStep : ∀ (isOpk : Bool) (sid : SessionId S) (kB : Fin S.N_id) (jB : Fin S.N_recv)
      (ol : Nat) (hdr : HandshakeHdr),
      querySid? q = some sid →
      (sid ∉ dst.stBase.respSessions.map (·.sid) ∨
        (if isOpk then dst.stBase.usedRecvOPK.any fun t => t == (kB.val, jB.val, ol)
         else dst.stBase.usedRecvNoOPK.any fun t => t == (kB.val, jB.val, ol)) = true) →
      (∀ st m, (activePrfRichStep P M_send roMode allowRevealDh q st).run m =
        (activeAcceptCore P isOpk sid kB jB ol hdr
          (fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
            match activeFirstSlot bEntry.revSlots hdr.kemCt with
            | none =>
                match P.kemDecaps bEntry.pqSk hdr.kemCt with
                | none => return (none, st'.prfCache)
                | some ss =>
                    let m0 ← get
                    set { m0 with respMeta := (sid, none) :: m0.respMeta }
                    return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
            | some slotMin =>
                let tag : ActiveTag := ((bEntry.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
                let (dk, cache') ← richEvalSlot st' tag
                let m0 ← get
                set { m0 with respMeta := (sid, some tag) :: m0.respMeta }
                return (some dk, cache'))
          st).run m) →
      activeDefStep P M_send roMode allowRevealDh q dst =
        (do
          let st := dst.stBase
          let m := dst.hmeta
          let opkIdOk := if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none
          let hdrOk := (hdr.spkId == UInt32.ofNat jB.val) && (hdr.pqspkId == UInt32.ofNat jB.val) &&
            opkIdOk && (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32) &&
            (hdr.kemCt.length == SignalPqxdh.kyberCtLen)
          let usedOk :=
            if isOpk then !st.usedRecvOPK.any fun t => t == (kB.val, jB.val, ol)
            else !st.usedRecvNoOPK.any fun t => t == (kB.val, jB.val, ol)
          if !(hdrOk && usedOk) then return (.noneResp, dst)
          let ikAP8 := P.pow8 hdr.ikAPk
          if !activeKoskSenderOk st.principals st.advKeysP8 ikAP8 then return (.noneResp, dst)
          let some (_, kEntry) := st.principals.find? fun p => p.1 == kB.val | return (.noneResp, dst)
          let some (_, bEntry) := st.spkBundles.find? fun p => p.1 == (kB.val, jB.val) | return (.noneResp, dst)
          let some oEntry :=
            (if isOpk then
               match st.opkEntries.find? fun p => p.1 == (kB.val, jB.val, ol) with
               | none => none
               | some (_, o) => if o.consumed then none else some o
             else some ⟨[], [], [], false⟩)
            | return (.noneResp, dst)
          let replayOk := !st.seenTriples.any fun t =>
            t.1 == kB.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2
          if !replayOk then return (.noneResp, dst)
          if !P.isCanonical hdr.ekAPk then return (.noneResp, dst)
          let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
          let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
          let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
          let dh4? := if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none
          let z32 := List.replicate 32 (0 : UInt8)
          let dhOk := (dh1 != z32) && (dh2 != z32) && (dh3 != z32) &&
            dh4?.elim true (fun d4 => d4 != z32)
          if !dhOk then return (.noneResp, dst)
          let opkP8? := if isOpk then some oEntry.opkPkP8 else none
          let pKeys : ActivePKeys :=
            { ikAP8 := ikAP8, peerIkP8 := kEntry.ikAPkP8, peerSpkP8 := bEntry.spkPkP8,
              peerOpkP8? := opkP8?, ekAPk := hdr.ekAPk, peerPqspk := bEntry.pqPk, kemCt := hdr.kemCt }
          let senderHon := (activeFindHonestPrin st.principals ikAP8).isSome
          let opks' :=
            if isOpk then
              st.opkEntries.map fun (idx, o) =>
                if idx == (kB.val, jB.val, ol) then (idx, { o with consumed := true }) else (idx, o)
            else st.opkEntries
          let uOpk' := if isOpk then (kB.val, jB.val, ol) :: st.usedRecvOPK else st.usedRecvOPK
          let uNoOpk' := if isOpk then st.usedRecvNoOPK else (kB.val, jB.val, ol) :: st.usedRecvNoOPK
          let triple' := (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)
          let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
          match activeFirstSlot bEntry.revSlots hdr.kemCt with
          | none =>
              match P.kemDecaps bEntry.pqSk hdr.kemCt with
              | none => return (.noneResp, dst)
              | some ss =>
                  let detDk := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)
                  let respEntry : ActiveRespSess S :=
                    { sid, senderHon, tested := false, revealed := false, pKeys,
                      drKeyReal := detDk, drKeyRand := default }
                  let st' := { st with
                    opkEntries := opks', respSessions := respEntry :: st.respSessions,
                    usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: st.seenTriples,
                    recvCnt := st.recvCnt + 1 }
                  let m' := { m with respMeta := (sid, none) :: m.respMeta }
                  let dst' := { dst with stBase := st', hmeta := m', randKeys := randKeys' }
                  return (if senderHon then .acceptFreshResp else .drKeyResp detDk, dst')
          | some slotMin =>
              let tag : ActiveTag := ((bEntry.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
              let respEntry : ActiveRespSess S :=
                { sid, senderHon, tested := false, revealed := false, pKeys,
                  drKeyReal := default, drKeyRand := default }
              let st' := { st with
                opkEntries := opks', respSessions := respEntry :: st.respSessions,
                usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: st.seenTriples,
                recvCnt := st.recvCnt + 1 }
              let m' := { m with respMeta := (sid, some tag) :: m.respMeta }
              let prfTags' := if dst.prfTags.any (· == tag) then dst.prfTags else tag :: dst.prfTags
              if senderHon then
                return (.acceptFreshResp, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
              else if isDeadRich st' m' then
                return (.drKeyResp default, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
              else
                match dst.knownLeak.find? fun p => p.1 == tag with
                | some (_, dk) =>
                    return (.drKeyResp dk, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
                | none =>
                    let dk ← sampleDRKey96
                    return (.drKeyResp dk,
                      { dst with
                        stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys',
                        knownLeak := (tag, dk) :: dst.knownLeak })) →
      (fill secb dst >>= fun (st, m) =>
        (activePrfRichStep P M_send roMode allowRevealDh q st).run m >>= fun ((r, st'), m') =>
          contRich r st' m') =ᵈ
        (activeDefStep P M_send roMode allowRevealDh q dst >>= fun (r, dst') =>
          contDef r dst') := by
    intro isOpk sid kB jB ol hdr _ hUsedOrNm hRichDef hDefDef
    have hRunIte : ∀ {α : Type} (c : Prop) [Decidable c] (a b : StateT (Hop4Meta S) ProbComp α) (s : Hop4Meta S),
        (if c then a else b).run s = if c then a.run s else b.run s := by
      intro _ c _ a b s; split_ifs <;> rfl
    rw [hDefDef]
    simp only [hRichDef, fill, activeAcceptCore, assembleState, hRunIte, StateT.run_pure, bind_assoc, pure_bind]
    by_cases hHdrUsed : (!(((hdr.spkId == UInt32.ofNat jB.val) && (hdr.pqspkId == UInt32.ofNat jB.val) &&
        (if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
        (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32) &&
        (hdr.kemCt.length == SignalPqxdh.kyberCtLen)) &&
        (if isOpk then !dst.stBase.usedRecvOPK.any fun t => t == (kB.val, jB.val, ol)
         else !dst.stBase.usedRecvNoOPK.any fun t => t == (kB.val, jB.val, ol)))) = true
    · simp only [hHdrUsed, ↓reduceIte, pure_bind]
      exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
    · simp only [eq_false hHdrUsed, ↓reduceIte]
      have hHdrTrue : (((hdr.spkId == UInt32.ofNat jB.val) && (hdr.pqspkId == UInt32.ofNat jB.val) &&
          (if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
          (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32) &&
          (hdr.kemCt.length == SignalPqxdh.kyberCtLen)) &&
          (if isOpk then !dst.stBase.usedRecvOPK.any fun t => t == (kB.val, jB.val, ol)
           else !dst.stBase.usedRecvNoOPK.any fun t => t == (kB.val, jB.val, ol))) = true :=
        Bool.eq_true_of_not_eq_false (fun hF => hHdrUsed (by rw [hF]; rfl))
      have hSidNotIn : ∀ r ∈ dst.stBase.respSessions, sid ≠ r.sid := by
        intro r hr hEq
        rcases hUsedOrNm with hNm | hUsed
        · exact hNm (List.mem_map.mpr ⟨r, hr, hEq.symm⟩)
        · have hU := (Bool.and_eq_true _ _ |>.mp hHdrTrue).2
          cases isOpk <;> simp only [↓reduceIte, Bool.false_eq_true] at hUsed hU <;> rw [hUsed] at hU <;> cases hU
      have hHdrT : hdr.spkId = UInt32.ofNat jB.val ∧ hdr.pqspkId = UInt32.ofNat jB.val := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hHdrTrue
        exact ⟨hHdrTrue.1.1.1.1.1.1, hHdrTrue.1.1.1.1.1.2⟩
      by_cases hKosk : (!activeKoskSenderOk dst.stBase.principals dst.stBase.advKeysP8 (P.pow8 hdr.ikAPk)) = true
      · simp only [hKosk, ↓reduceIte, pure_bind]
        exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
      · simp only [eq_false hKosk, ↓reduceIte]
        cases hFK : dst.stBase.principals.find? fun p => p.1 == kB.val with
        | none =>
            simp only [StateT.run_pure, pure_bind]
            exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
        | some kPair =>
            rcases kPair with ⟨kIdx, kEntry⟩
            have hkEq : kIdx = kB.val := by simpa using List.find?_some hFK
            subst hkEq
            cases hFB : dst.stBase.spkBundles.find? fun p => p.1 == (kB.val, jB.val) with
            | none =>
                simp only [StateT.run_pure, pure_bind]
                exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
            | some bPair =>
                rcases bPair with ⟨bKey, bEntry⟩
                have hbKeyEq : bKey = (kB.val, jB.val) := by
                  have h := List.find?_some hFB; simpa [Prod.ext_iff] using h
                subst hbKeyEq
                dsimp only
                cases hO : (if isOpk then
                    match dst.stBase.opkEntries.find? fun p => p.1 == (kB.val, jB.val, ol) with
                    | none => none | some (_, o) => if o.consumed then none else some o
                  else some ⟨[], [], [], false⟩) with
                | none =>
                    simp only [StateT.run_pure, pure_bind]
                    exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
                | some oEntry =>
                    simp only [hRunIte]
                    by_cases hRepNeg : (!(!dst.stBase.seenTriples.any fun t =>
                        t.1 == kB.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2)) = true
                    · simp only [hRepNeg, ↓reduceIte, StateT.run_pure, pure_bind]
                      exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
                    · simp only [eq_false hRepNeg, ↓reduceIte]
                      have hTripleNm : (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∉ dst.stBase.seenTriples := by
                        intro hM
                        have hA : (dst.stBase.seenTriples.any fun t =>
                            t.1 == kB.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId &&
                            hdr.ekAPk == t.2.2.2) = true := List.any_eq_true.mpr ⟨_, hM, by simp⟩
                        simp [hA] at hRepNeg
                      by_cases hCan : (!P.isCanonical hdr.ekAPk) = true
                      · simp only [hCan, ↓reduceIte, StateT.run_pure, pure_bind]
                        exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
                      · simp only [eq_false hCan, ↓reduceIte]
                        by_cases hDhOk : (!((P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 (0 : UInt8)) &&
                            (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 (0 : UInt8)) &&
                            (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 (0 : UInt8)) &&
                            (if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none).elim true
                              (fun d4 => d4 != List.replicate 32 (0 : UInt8)))) = true
                        · simp only [hDhOk, ↓reduceIte, StateT.run_pure, pure_bind]
                          exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
                        · simp only [eq_false hDhOk, ↓reduceIte, StateT.run_bind, bind_assoc]
                          let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
                          let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
                          let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
                          let dh4? := if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none
                          let opkP8? := if isOpk then some oEntry.opkPkP8 else none
                          let pKeys : ActivePKeys :=
                            { ikAP8 := P.pow8 hdr.ikAPk, peerIkP8 := kEntry.ikAPkP8, peerSpkP8 := bEntry.spkPkP8,
                              peerOpkP8? := opkP8?, ekAPk := hdr.ekAPk, peerPqspk := bEntry.pqPk, kemCt := hdr.kemCt }
                          let senderHon := (activeFindHonestPrin dst.stBase.principals (P.pow8 hdr.ikAPk)).isSome
                          let opks' := if isOpk then
                              dst.stBase.opkEntries.map fun (idx, o) =>
                                if idx == (kB.val, jB.val, ol) then (idx, { o with consumed := true }) else (idx, o)
                            else dst.stBase.opkEntries
                          let uOpk' := if isOpk then (kB.val, jB.val, ol) :: dst.stBase.usedRecvOPK else dst.stBase.usedRecvOPK
                          let uNoOpk' := if isOpk then dst.stBase.usedRecvNoOPK else (kB.val, jB.val, ol) :: dst.stBase.usedRecvNoOPK
                          let triple' := (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)
                          let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
                          -- No existing responder in `dst.stBase.respSessions` has `pKeys` (via `¬ badPk` + `hTripleNm`!)
                          have hNoOldRespPK : ∀ r ∈ dst.stBase.respSessions, r.pKeys ≠ pKeys := by
                            intro r hr hEqPK
                            obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                            rcases List.getElem_of_mem hr with ⟨idx, hIdx, rfl⟩
                            have hIdx' : idx < (assembleState false pm0 rm0 dst).1.respSessions.length := by
                              simpa [assembleState] using hIdx
                            rcases hR0.respWf idx hIdx' with
                              ⟨k0, j0, e0, b0, _, _, _, _, hTr0, _, _, hSpk0, _, hPq0, _, _, _, _, _, _, _⟩
                            have hPqEq : b0.pqPk = bEntry.pqPk := by
                              have hPq0' : dst.stBase.respSessions[idx].pKeys.peerPqspk = b0.pqPk := by
                                simpa [assembleState, assembleResp] using hPq0
                              exact hPq0'.symm.trans (congrArg ActivePKeys.peerPqspk hEqPK)
                            have hBMem : ((kB.val, jB.val), bEntry) ∈ (assembleState false pm0 rm0 dst).1.spkBundles :=
                              List.mem_of_find?_eq_some hFB
                            have hSpkEq := mem_unique_of_map_nodup (hR0.spksPqPkNodup hNoPk) hSpk0 hBMem hPqEq
                            have hk0Eq : k0 = kB.val := congrArg (fun x => x.1.1) hSpkEq
                            have hj0Eq : j0 = jB.val := congrArg (fun x => x.1.2) hSpkEq
                            have hEk0Eq : dst.stBase.respSessions[idx].pKeys.ekAPk = hdr.ekAPk :=
                              congrArg ActivePKeys.ekAPk hEqPK
                            have hLenTr : idx < dst.stBase.seenTriples.length := by
                              have hL := hR0.seenTriplesLen; simp only [assembleState, List.length_map] at hL; omega
                            have hInTr : (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∈ dst.stBase.seenTriples := by
                              have hMemTr : dst.stBase.seenTriples[idx]'hLenTr ∈ dst.stBase.seenTriples :=
                                List.getElem_mem _
                              have hEqTr : dst.stBase.seenTriples[idx]'hLenTr =
                                  (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) := by
                                simpa [assembleState, assembleResp, hk0Eq, hj0Eq, hEk0Eq, hHdrT.1, hHdrT.2] using hTr0
                              exact hEqTr ▸ hMemTr
                            exact hTripleNm hInTr
                          -- Reusable helper: commute `drKeyRand` lookup/sampling with `fillList randKeys`!
                          have hAccRandComm :
                              ∀ (tag? : Option ActiveTag) (detDk : DRKey) (prfTags' : List ActiveTag)
                                (knownLeak' : List (ActiveTag × DRKey)) (pm' : List (ActiveTag × DRKey))
                                (dk : DRKey) (resp : KeyIndResponse),
                                (match tag? with | some t => dk = lookupKey pm' t | none => dk = detDk) →
                                let respEntry : ActiveRespSess S :=
                                  { sid, senderHon, tested := false, revealed := false, pKeys,
                                    drKeyReal := detDk, drKeyRand := default }
                                let st' := { dst.stBase with
                                  opkEntries := opks',
                                  respSessions := respEntry :: dst.stBase.respSessions,
                                  usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                  seenTriples := triple' :: dst.stBase.seenTriples,
                                  recvCnt := dst.stBase.recvCnt + 1 }
                                let m' := { dst.hmeta with respMeta := (sid, tag?) :: dst.hmeta.respMeta }
                                let dst' := { dst with
                                  stBase := st', hmeta := m', prfTags := prfTags',
                                  randKeys := randKeys', knownLeak := knownLeak' }
                                (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                  (match (dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm)).find? fun s => s.pKeys == pKeys with
                                   | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                    contRich resp
                                      { dst.stBase with
                                        secb := secb, opkEntries := opks',
                                        sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm),
                                        respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                          dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm),
                                        usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                        seenTriples := triple' :: dst.stBase.seenTriples,
                                        recvCnt := dst.stBase.recvCnt + 1,
                                        prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } m') =ᵈ
                                  (fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                    contRich resp (assembleState secb pm' rm' dst').1 m') := by
                            intro tag? detDk prfTags' knownLeak' pm' dk resp hDkMatch respEntry st' m' dst'
                            have hRKEq : randKnown secb dst' = randKnown secb dst := by
                              cases secb <;> rfl
                            have hDstRK : dst'.randKeys = randKeys' := rfl
                            rw [hRKEq, hDstRK]
                            have hFst : m'.findRespTag respEntry.sid = tag? := by
                              simp [m', respEntry, Hop4Meta.findRespTag]
                            have hMapInit : assembleInit m' = assembleInit dst.hmeta := rfl
                            cases hInRK : dst.randKeys.any (· == pKeys) with
                            | true =>
                                simp only [randKeys', hInRK, ↓reduceIte]
                                have hPKM : pKeys ∈ dst.randKeys := by
                                  rcases List.any_eq_true.mp hInRK with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                have hExS : ∃ s0 ∈ dst.stBase.sessions, s0.pKeys = pKeys := by
                                  rcases (hInv.randKeysMem pKeys).mp hPKM with hS | ⟨r0, hr0, hEq⟩
                                  · exact hS
                                  · exact absurd hEq (hNoOldRespPK r0 hr0)
                                rcases hExS with ⟨s0, hs0, hS0PK⟩
                                cases hFS : dst.stBase.sessions.find? fun s => s.pKeys == pKeys with
                                | none => exact absurd (beq_iff_eq.mpr hS0PK) (by simpa using List.find?_eq_none.mp hFS s0 hs0)
                                | some sHit =>
                                    have hSHitPK : sHit.pKeys = pKeys := by simpa using List.find?_some hFS
                                    refine evalDistEq_bind_right_of_mem_support _ fun rm _ => ?_
                                    rw [find?_map_assembleInit_pKeys, hFS]
                                    simp only [Option.map_some, pure_bind, assembleInit, hSHitPK,
                                      assembleState, dst', st', List.map_cons, assembleResp,
                                      hFst, hMapInit]
                                    have hMapM' : dst.stBase.respSessions.map (assembleResp m' pm' rm) =
                                        dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm) :=
                                      map_assembleResp_cons_meta pm' rm dst.stBase.respSessions hSidNotIn
                                    rw [hMapM']
                                    cases hT : tag? <;> simp [hT] at hDkMatch <;> simp [respEntry, hDkMatch]
                            | false =>
                                simp only [randKeys', hInRK, Bool.false_eq_true, ↓reduceIte]
                                have hPKNm : pKeys ∉ dst.randKeys := fun hM => by
                                  have hA : (dst.randKeys.any (· == pKeys)) = true :=
                                    List.any_eq_true.mpr ⟨pKeys, hM, beq_self_eq_true pKeys⟩
                                  rw [hInRK] at hA; cases hA
                                have hFS : dst.stBase.sessions.find? (fun s => s.pKeys == pKeys) = none := by
                                  rw [List.find?_eq_none]; intro s hs; simp only [beq_iff_eq]; intro hEq
                                  exact hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inl ⟨s, hs, hEq⟩))
                                have hNoI : ∀ s ∈ dst.stBase.sessions, pKeys ≠ s.pKeys := fun s hs hEq =>
                                  hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inl ⟨s, hs, hEq.symm⟩))
                                have hNoR : ∀ r ∈ dst.stBase.respSessions, pKeys ≠ r.pKeys := fun r hr hEq =>
                                  hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
                                have hL :
                                    (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                      (match (dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm)).find? fun s => s.pKeys == pKeys with
                                       | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                        contRich resp
                                          { dst.stBase with
                                            secb := secb, opkEntries := opks',
                                            sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm),
                                            respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                              dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm),
                                            usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                            seenTriples := triple' :: dst.stBase.seenTriples,
                                            recvCnt := dst.stBase.recvCnt + 1,
                                            prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } m') =
                                    ((fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                      sampleDRKey96 >>= fun drk => pure ((pKeys, drk) :: rm)) >>= fun rm' =>
                                        contRich resp (assembleState secb pm' rm' dst').1 m') := by
                                  simp only [bind_assoc, pure_bind]
                                  refine bind_congr fun rm => ?_
                                  rw [find?_map_assembleInit_pKeys, hFS]
                                  simp only [Option.map_none]
                                  refine bind_congr fun drk => ?_
                                  have hLk : lookupKey ((pKeys, drk) :: rm) respEntry.pKeys = drk :=
                                    lookupKey_cons_self rm pKeys drk
                                  simp only [assembleState, dst', st', List.map_cons, assembleResp,
                                    hFst, hMapInit, hLk]
                                  have hMapM' : dst.stBase.respSessions.map (assembleResp m' pm' ((pKeys, drk) :: rm)) =
                                      dst.stBase.respSessions.map (assembleResp dst.hmeta pm' ((pKeys, drk) :: rm)) :=
                                    map_assembleResp_cons_meta pm' ((pKeys, drk) :: rm) dst.stBase.respSessions hSidNotIn
                                  rw [hMapM',
                                    map_assembleInit_cons_rand dst.hmeta pKeys drk pm' rm dst.stBase.sessions hNoI,
                                    map_assembleResp_cons_rand dst.hmeta pKeys drk pm' rm dst.stBase.respSessions hNoR]
                                  cases hT : tag? <;> simp [hT] at hDkMatch <;> simp [respEntry, hDkMatch]
                                rw [hL]
                                exact (fillList_cons_fresh (randKnown secb dst) pKeys dst.randKeys
                                  (hRandNotKnown pKeys hPKNm)).symm.bind_left _
                          -- Split on `activeFirstSlot bEntry.revSlots hdr.kemCt`!
                          cases hFirst : activeFirstSlot bEntry.revSlots hdr.kemCt with
                          | none =>
                              cases hDec : P.kemDecaps bEntry.pqSk hdr.kemCt with
                              | none =>
                                  simp only [StateT.run_pure, pure_bind]
                                  exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
                              | some ss =>
                                  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
                                    bind_assoc, pure_bind]
                                  let detDk := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)
                                  let respEntry : ActiveRespSess S :=
                                    { sid, senderHon, tested := false, revealed := false, pKeys,
                                      drKeyReal := detDk, drKeyRand := default }
                                  let st' := { dst.stBase with
                                    opkEntries := opks',
                                    respSessions := respEntry :: dst.stBase.respSessions,
                                    usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                    seenTriples := triple' :: dst.stBase.seenTriples,
                                    recvCnt := dst.stBase.recvCnt + 1 }
                                  let m' := { dst.hmeta with respMeta := (sid, none) :: dst.hmeta.respMeta }
                                  let dst' := { dst with stBase := st', hmeta := m', randKeys := randKeys' }
                                  cases hD' : isDeadRich st' m' with
                                  | true =>
                                      rw [hDeadDef _ dst' hD']
                                      refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                                        (evalDistEq_bind_right_of_mem_support _ fun rm _ =>
                                          (evalDistEq_bind_right_of_mem_support _ fun drk _ => by
                                            rw [hDeadRich _ _ _ (by
                                              have hEqD : isDeadRich { dst.stBase with
                                                  secb := secb, opkEntries := opks',
                                                  sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                  respSessions := { respEntry with drKeyRand := drk } ::
                                                    dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                  usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                  seenTriples := triple' :: dst.stBase.seenTriples,
                                                  recvCnt := dst.stBase.recvCnt + 1,
                                                  prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } m' = isDeadRich st' m' := by
                                                simp only [isDeadRich, st', respEntry, List.any_cons, List.any_map,
                                                  Function.comp_def, assembleInit, assembleResp]
                                              rw [hEqD]; exact hD')]).trans (evalDistEq_bind_const _ _)).trans
                                          (evalDistEq_bind_const _ _)).trans (evalDistEq_bind_const _ _)
                                  | false =>
                                      have hInv' : DefInv P M_send dst' := {
                                        rich := hMkRich dst' hInv.prfTagsNd hInv.initTagsIn
                                          (fun r hr t ht => by
                                            rcases List.mem_cons.mp hr with rfl | hrOld
                                            · simp [dst', m', respEntry, Hop4Meta.findRespTag] at ht
                                            · have hEq : m'.findRespTag r.sid = dst.hmeta.findRespTag r.sid := by
                                                unfold Hop4Meta.findRespTag; simp [m', beq_false_of_ne (hSidNotIn r hrOld)]
                                              exact hInv.respTagsIn r hrOld t (hEq.symm.trans ht))
                                          (by
                                            obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
                                            have hInitM : ∀ pm rm, assembleInit m' pm rm = assembleInit dst.hmeta pm rm := fun _ _ => rfl
                                            cases hFS : dst.stBase.sessions.find? fun s => s.pKeys == pKeys with
                                            | some sHit =>
                                                have hSHitPK : sHit.pKeys = pKeys := by simpa using List.find?_some hFS
                                                refine ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0,
                                                  if senderHon then .acceptFreshResp else .drKeyResp detDk, ?_⟩
                                                rw [hRichDef]; unfold activeAcceptCore
                                                simp only [assembleState, eq_false hHdrUsed, eq_false hKosk,
                                                  eq_false hRepNeg, eq_false hCan, ↓reduceIte, hFK, hFB]
                                                erw [hO]
                                                simp only [eq_false hDhOk, ↓reduceIte, hFirst, hDec,
                                                  StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                                                  StateT.run_pure, bind_assoc, pure_bind,
                                                  mem_support_bind_iff, mem_support_pure_iff]
                                                have hStEq : ({ dst.stBase with
                                                    secb := false, opkEntries := opks',
                                                    sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0),
                                                    respSessions := { respEntry with drKeyRand := lookupKey rm0 pKeys } ::
                                                      dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0),
                                                    usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                    seenTriples := triple' :: dst.stBase.seenTriples,
                                                    recvCnt := dst.stBase.recvCnt + 1,
                                                    prfCache := pm0.map fun p => (p.1.1, (p.1.2, p.2)) } : ActiveCoreState S) =
                                                    (assembleState false pm0 rm0 dst').1 := by
                                                  simp only [assembleState, dst', st', hInitM, m', respEntry, List.map_cons, assembleResp,
                                                    Hop4Meta.findRespTag, List.find?_cons, beq_self_eq_true, Option.bind_some]
                                                  rw [map_assembleResp_cons_meta pm0 rm0 dst.stBase.respSessions hSidNotIn]
                                                rw [find?_map_assembleInit_pKeys, hFS]
                                                simp only [Option.map_some, assembleInit, hSHitPK,
                                                  mem_support_pure_iff]
                                                simp only [assembleState] at hStEq
                                                exact ⟨lookupKey rm0 pKeys, rfl, by rw [← hStEq]; rfl⟩
                                            | none =>
                                                obtain ⟨drk, hdrk⟩ := support_sampleDRKey96_nonempty
                                                have hPKNm : pKeys ∉ dst.randKeys := fun hPKM => by
                                                  rcases (hInv.randKeysMem pKeys).mp hPKM with ⟨s0, hs0, hEq⟩ | ⟨r0, hr0, hEq⟩
                                                  · exact absurd (beq_iff_eq.mpr hEq) (by simpa using List.find?_eq_none.mp hFS s0 hs0)
                                                  · exact hNoOldRespPK r0 hr0 hEq
                                                have hNoI : ∀ s ∈ dst.stBase.sessions, pKeys ≠ s.pKeys := fun s hs hEq =>
                                                  hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inl ⟨s, hs, hEq.symm⟩))
                                                have hNoR : ∀ r ∈ dst.stBase.respSessions, pKeys ≠ r.pKeys := fun r hr hEq =>
                                                  hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
                                                refine ⟨pm0, rm0, pm0, (pKeys, drk) :: rm0, hpm0, hrm0, fillList_keys hpm0,
                                                  if senderHon then .acceptFreshResp else .drKeyResp detDk, ?_⟩
                                                rw [hRichDef]; unfold activeAcceptCore
                                                simp only [assembleState, eq_false hHdrUsed, eq_false hKosk,
                                                  eq_false hRepNeg, eq_false hCan, ↓reduceIte, hFK, hFB]
                                                erw [hO]
                                                simp only [eq_false hDhOk, ↓reduceIte, hFirst, hDec,
                                                  StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                                                  StateT.run_pure, bind_assoc, pure_bind,
                                                  mem_support_bind_iff, mem_support_pure_iff]
                                                have hStEq : ({ dst.stBase with
                                                    secb := false, opkEntries := opks',
                                                    sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0),
                                                    respSessions := { respEntry with drKeyRand := drk } ::
                                                      dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0),
                                                    usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                    seenTriples := triple' :: dst.stBase.seenTriples,
                                                    recvCnt := dst.stBase.recvCnt + 1,
                                                    prfCache := pm0.map fun p => (p.1.1, (p.1.2, p.2)) } : ActiveCoreState S) =
                                                    (assembleState false pm0 ((pKeys, drk) :: rm0) dst').1 := by
                                                  simp only [assembleState, dst', st', hInitM, m', respEntry, List.map_cons, assembleResp,
                                                    Hop4Meta.findRespTag, List.find?_cons, beq_self_eq_true, Option.bind_some, lookupKey_cons_self]
                                                  rw [map_assembleResp_cons_meta pm0 ((pKeys, drk) :: rm0) dst.stBase.respSessions hSidNotIn,
                                                    map_assembleInit_cons_rand dst.hmeta pKeys drk pm0 rm0 dst.stBase.sessions hNoI,
                                                    map_assembleResp_cons_rand dst.hmeta pKeys drk pm0 rm0 dst.stBase.respSessions hNoR]
                                                rw [find?_map_assembleInit_pKeys, hFS]
                                                simp only [Option.map_none]
                                                simp only [assembleState] at hStEq
                                                exact ⟨drk, hdrk, by rw [← hStEq]; rfl⟩),
                                        prfTagsNd := hInv.prfTagsNd,
                                        randKeysNd := by
                                          dsimp only [dst', randKeys']
                                          cases hIn : dst.randKeys.any (· == pKeys) with
                                          | true => simp [hInv.randKeysNd]
                                          | false =>
                                              simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
                                              refine ⟨fun hM => ?_, hInv.randKeysNd⟩
                                              have hA : (dst.randKeys.any (· == pKeys)) = true :=
                                                List.any_eq_true.mpr ⟨pKeys, hM, beq_self_eq_true pKeys⟩
                                              rw [hIn] at hA; exact Bool.noConfusion hA,
                                        initTagsIn := hInv.initTagsIn,
                                        respTagsIn := fun r hr t ht => by
                                          rcases List.mem_cons.mp hr with rfl | hrOld
                                          · simp [dst', m', respEntry, Hop4Meta.findRespTag] at ht
                                          · have hEq : m'.findRespTag r.sid = dst.hmeta.findRespTag r.sid := by
                                              unfold Hop4Meta.findRespTag; simp [m', beq_false_of_ne (hSidNotIn r hrOld)]
                                            exact hInv.respTagsIn r hrOld t (hEq.symm.trans ht),
                                        randKeysMem := fun pk => by
                                          dsimp only [dst', st', randKeys']
                                          cases hIn : dst.randKeys.any (· == pKeys) with
                                          | true =>
                                              have hPKM : pKeys ∈ dst.randKeys := by
                                                rcases List.any_eq_true.mp hIn with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                              simp only [↓reduceIte, hInv.randKeysMem]
                                              constructor
                                              · rintro (hS | ⟨r, hr, h⟩)
                                                · exact Or.inl hS
                                                · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, h⟩
                                              · rintro (hS | ⟨r, hr, h⟩)
                                                · exact Or.inl hS
                                                · rcases List.mem_cons.mp hr with rfl | hr'
                                                  · exact (hInv.randKeysMem pk).mp (h ▸ hPKM)
                                                  · exact Or.inr ⟨r, hr', h⟩
                                          | false =>
                                              simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, hInv.randKeysMem]
                                              constructor
                                              · rintro (rfl | hS | ⟨r, hr, h⟩)
                                                · exact Or.inr ⟨respEntry, Or.inl rfl, rfl⟩
                                                · exact Or.inl hS
                                                · exact Or.inr ⟨r, Or.inr hr, h⟩
                                              · rintro (hS | ⟨r, hr, h⟩)
                                                · exact Or.inr (Or.inl hS)
                                                · rcases hr with rfl | hr'
                                                  · exact Or.inl h.symm
                                                  · exact Or.inr (Or.inr ⟨r, hr', h⟩),
                                        leakWf := fun p hp => by
                                          obtain ⟨h1, h2⟩ := hInv.leakWf p hp
                                          refine ⟨h1, ?_⟩
                                          rcases h2 with hS | ⟨r, hr, hT, hB⟩
                                          · exact Or.inl hS
                                          · right; exact ⟨r, List.mem_cons_of_mem _ hr, by
                                              dsimp only [dst', m']; unfold Hop4Meta.findRespTag
                                              simp [beq_false_of_ne (hSidNotIn r hr)]; exact hT, hB⟩,
                                        testRealWf := fun p hp => by
                                          obtain ⟨h1, h2⟩ := hInv.testRealWf p hp
                                          refine ⟨h1, ?_⟩
                                          rcases h2 with hS | ⟨r, hr, hTe, hT⟩
                                          · exact Or.inl hS
                                          · right; exact ⟨r, List.mem_cons_of_mem _ hr, hTe, by
                                              dsimp only [dst', m']; unfold Hop4Meta.findRespTag
                                              simp [beq_false_of_ne (hSidNotIn r hr)]; exact hT⟩,
                                        testRandWf := fun p hp => by
                                          rcases hInv.testRandWf p hp with hS | ⟨r, hr, hTe, hPK⟩
                                          · exact Or.inl hS
                                          · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hTe, hPK⟩,
                                        testedSync := ⟨hInv.testedSync.1, fun r hr hTe => by
                                          rcases List.mem_cons.mp hr with rfl | hrOld
                                          · simp [respEntry] at hTe
                                          · obtain ⟨t, dk, hT, h1, h2⟩ := hInv.testedSync.2 r hrOld hTe
                                            exact ⟨t, dk, by
                                              dsimp only [dst', m']; unfold Hop4Meta.findRespTag
                                              simp [beq_false_of_ne (hSidNotIn r hrOld)]; exact hT, h1, h2⟩⟩ }
                                      refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                                        hAccRandComm none detDk dst.prfTags dst.knownLeak pm detDk
                                          (if senderHon then .acceptFreshResp else .drKeyResp detDk) rfl).trans ?_
                                      have hEqF : (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                          fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                            contRich (if senderHon then .acceptFreshResp else .drKeyResp detDk)
                                              (assembleState secb pm rm' dst').1 m') =
                                          (fill secb dst' >>= fun (st0, m0) =>
                                            contRich (if senderHon then .acceptFreshResp else .drKeyResp detDk) st0 m0) := by
                                        unfold fill; simp only [dst', prfKnown, bind_assoc, pure_bind]; rfl
                                      rw [hEqF]
                                      exact hCont _ dst' hD' hInv'
                          | some slotMin =>
                              let tag : ActiveTag := ((bEntry.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
                              let respEntry : ActiveRespSess S :=
                                { sid, senderHon, tested := false, revealed := false, pKeys,
                                  drKeyReal := default, drKeyRand := default }
                              let st' := { dst.stBase with
                                opkEntries := opks',
                                respSessions := respEntry :: dst.stBase.respSessions,
                                usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                seenTriples := triple' :: dst.stBase.seenTriples,
                                recvCnt := dst.stBase.recvCnt + 1 }
                              let m' := { dst.hmeta with respMeta := (sid, some tag) :: dst.hmeta.respMeta }
                              let prfTags' := if dst.prfTags.any (· == tag) then dst.prfTags else tag :: dst.prfTags
                              cases hD' : isDeadRich st' m' with
                              | true =>
                                  have hEqDead : ∀ pm rm dk drk cache',
                                      isDeadRich { dst.stBase with
                                        secb := secb, opkEntries := opks',
                                        sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                        respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                          dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                        usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                        seenTriples := triple' :: dst.stBase.seenTriples,
                                        recvCnt := dst.stBase.recvCnt + 1, prfCache := cache' } m' =
                                        isDeadRich st' m' := fun pm rm dk drk cache' => by
                                    unfold isDeadRich
                                    simp only [List.any_cons, List.any_map, Function.comp_def,
                                      assembleInit, assembleResp]
                                    rfl
                                  have hRichEvalM : ∀ (st0 : ActiveCoreState S) (t0 : ActiveTag)
                                      (res : DRKey × List ActivePrfEntry) (m0 : Hop4Meta S),
                                      (res, m0) ∈ support ((richEvalSlot st0 t0).run dst.hmeta) →
                                      m0 = dst.hmeta := by
                                    intro st0 t0 res m0 hmem
                                    unfold richEvalSlot at hmem
                                    cases hFC : activeFindPrfCache st0.prfCache t0.1.1 t0.1.2 t0.2 with
                                    | some _ =>
                                        simp only [hFC, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hmem
                                        exact hmem.2
                                    | none =>
                                        simp only [hFC, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                                          bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff,
                                          Prod.mk.injEq] at hmem
                                        rcases hmem with ⟨_, _, _, rfl⟩
                                        rfl
                                  let dst' : ActiveDefState S :=
                                    { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' }
                                  have hKillL : ∀ (respF : DRKey → KeyIndResponse),
                                      (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                        fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                          (richEvalSlot { dst.stBase with
                                              secb := secb,
                                              sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                              respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                              prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                            fun ((dk, cache'), m0) =>
                                              (match (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).find? fun s => s.pKeys == pKeys with
                                               | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                                contRich (respF dk)
                                                  { dst.stBase with
                                                    secb := secb, opkEntries := opks',
                                                    sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                    respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                                      dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                    usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                    seenTriples := triple' :: dst.stBase.seenTriples,
                                                    recvCnt := dst.stBase.recvCnt + 1, prfCache := cache' }
                                                  { m0 with respMeta := (sid, some tag) :: m0.respMeta }) =ᵈ
                                        (pure none : ProbComp (Option Bool)) := fun respF =>
                                    (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                                      (evalDistEq_bind_right_of_mem_support _ fun rm _ =>
                                        (evalDistEq_bind_right_of_mem_support _ fun ((dk, cache'), m0) hm0 =>
                                          (evalDistEq_bind_right_of_mem_support _ fun drk _ => by
                                            have hM0 := hRichEvalM _ _ _ _ hm0
                                            subst hM0
                                            rw [hDeadRich _ _ _ ((hEqDead pm rm dk drk cache').trans hD')]).trans
                                            (evalDistEq_bind_const _ _)).trans
                                          (evalDistEq_bind_const _ _)).trans
                                        (evalDistEq_bind_const _ _)).trans (evalDistEq_bind_const _ _)
                                  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_lift,
                                    StateT.run_pure, bind_assoc, pure_bind]
                                  have hR : ((if senderHon = true then pure (KeyIndResponse.acceptFreshResp, dst')
                                        else if isDeadRich st' m' = true then pure (KeyIndResponse.drKeyResp default, dst')
                                        else match dst.knownLeak.find? fun p => p.1 == tag with
                                          | some (_, dk) => pure (KeyIndResponse.drKeyResp dk, dst')
                                          | none => sampleDRKey96 >>= fun dk =>
                                              pure (KeyIndResponse.drKeyResp dk,
                                                { dst' with knownLeak := (tag, dk) :: dst.knownLeak })) >>=
                                      fun x => contDef x.1 x.2) = (pure none : ProbComp (Option Bool)) := by
                                    rcases Bool.eq_false_or_eq_true senderHon with hSH | hSH
                                    · simp only [hSH, ↓reduceIte, pure_bind]
                                      exact hDeadDef _ dst' hD'
                                    · simp only [hSH, Bool.false_eq_true, hD', ↓reduceIte, pure_bind]
                                      exact hDeadDef _ dst' hD'
                                  exact (hKillL (fun dk => if senderHon then .acceptFreshResp else .drKeyResp dk)).trans
                                    (hR.symm ▸ EvalDistEq.refl _)
                              | false =>
                                  have hTagsNd' : prfTags'.Nodup := by
                                    dsimp only [prfTags']
                                    cases hIn : dst.prfTags.any (· == tag) with
                                    | true => simp [hInv.prfTagsNd]
                                    | false =>
                                        simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
                                        refine ⟨fun hM => ?_, hInv.prfTagsNd⟩
                                        have hA : (dst.prfTags.any (· == tag)) = true :=
                                          List.any_eq_true.mpr ⟨tag, hM, beq_self_eq_true tag⟩
                                        rw [hIn] at hA; cases hA
                                  have hTagsSub : ∀ t, t ∈ dst.prfTags → t ∈ prfTags' := fun t ht => by
                                    dsimp only [prfTags']; split_ifs <;> simp [ht]
                                  have hTagIn' : tag ∈ prfTags' := by
                                    dsimp only [prfTags']
                                    cases hIn : dst.prfTags.any (· == tag) with
                                    | true => rcases List.any_eq_true.mp hIn with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                    | false => simp
                                  have hMkAccInv :
                                      ∀ (knownLeak' : List (ActiveTag × DRKey)),
                                        (∀ p ∈ knownLeak', p.1 ∈ prfTags' ∧
                                          (p ∈ dst.knownLeak ∨ (tag = p.1 ∧ senderHon = false))) →
                                        DefInv P M_send { dst with
                                          stBase := st', hmeta := m',
                                          prfTags := prfTags', randKeys := randKeys', knownLeak := knownLeak' } :=
                                    fun knownLeak' hLeakWf' => by
                                    let dst' := { dst with
                                      stBase := st', hmeta := m', prfTags := prfTags',
                                      randKeys := randKeys', knownLeak := knownLeak' }
                                    have hBaseSt : ∀ pm0 rm0,
                                        pm0 ∈ support (fillList (prfKnown false dst) dst.prfTags) →
                                        rm0 ∈ support (fillList (randKnown false dst) dst.randKeys) →
                                        ∃ pm' rm', pm'.map Prod.fst = prfTags' ∧
                                          ∃ r0, ((r0, (assembleState false pm' rm' dst').1), m') ∈
                                            support ((activePrfRichStep P M_send roMode allowRevealDh q
                                              (assembleState false pm0 rm0 dst).1).run dst.hmeta) := by
                                      intro pm0 rm0 hpm0 hrm0
                                      have hInitM : ∀ pm rm, assembleInit m' pm rm = assembleInit dst.hmeta pm rm := fun _ _ => rfl
                                      have hPm' : ∃ dk0 pm', pm'.map Prod.fst = prfTags' ∧
                                          dk0 = lookupKey pm' tag ∧
                                          ((dk0, pm'.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta) ∈
                                            support ((richEvalSlot (assembleState false pm0 rm0 dst).1 tag).run dst.hmeta) ∧
                                          (∀ s ∈ dst.stBase.sessions, assembleInit dst.hmeta pm' rm0 s = assembleInit dst.hmeta pm0 rm0 s) ∧
                                          (∀ r ∈ dst.stBase.respSessions, assembleResp dst.hmeta pm' rm0 r = assembleResp dst.hmeta pm0 rm0 r) := by
                                        cases hInT : dst.prfTags.any (· == tag) with
                                        | true =>
                                            have hTM : tag ∈ dst.prfTags := by
                                              rcases List.any_eq_true.mp hInT with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                            refine ⟨lookupKey pm0 tag, pm0, by simp [prfTags', hInT, fillList_keys hpm0], rfl, ?_,
                                              fun _ _ => rfl, fun _ _ => rfl⟩
                                            unfold richEvalSlot
                                            simp only [assembleState]
                                            rw [activeFindPrfCache_of_fillList_mem hpm0 hTM]; simp
                                        | false =>
                                            have hTNm : tag ∉ dst.prfTags := fun hM => by
                                              have hA : (dst.prfTags.any (· == tag)) = true :=
                                                List.any_eq_true.mpr ⟨tag, hM, beq_self_eq_true tag⟩
                                              rw [hInT] at hA; cases hA
                                            obtain ⟨dk0, hdk0⟩ := support_sampleDRKey96_nonempty
                                            refine ⟨dk0, (tag, dk0) :: pm0, by simp [prfTags', hInT, fillList_keys hpm0],
                                              (lookupKey_cons_self pm0 tag dk0).symm, ?_,
                                              fun s hs => by
                                                unfold assembleInit
                                                cases hF : dst.hmeta.findInitTag s.sid with
                                                | none => rfl
                                                | some t0 =>
                                                    have hNe : tag ≠ t0 := fun h => hTNm (h ▸ hInv.initTagsIn s hs t0 hF)
                                                    simp [lookupKey_cons_ne pm0 dk0 hNe],
                                              fun r hr => by
                                                unfold assembleResp
                                                cases hF : dst.hmeta.findRespTag r.sid with
                                                | none => rfl
                                                | some t0 =>
                                                    have hNe : tag ≠ t0 := fun h => hTNm (h ▸ hInv.respTagsIn r hr t0 hF)
                                                    simp [lookupKey_cons_ne pm0 dk0 hNe]⟩
                                            unfold richEvalSlot
                                            simp only [assembleState]
                                            rw [activeFindPrfCache_of_fillList_not_mem hpm0 hTNm]
                                            simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure,
                                              bind_assoc, pure_bind,
                                              mem_support_bind_iff, mem_support_pure_iff]
                                            exact ⟨dk0, hdk0, rfl⟩
                                      rcases hPm' with ⟨dk0, pm', hK', hDk0, hRichSl, hOldI, hOldR⟩
                                      cases hFS : dst.stBase.sessions.find? fun s => s.pKeys == pKeys with
                                      | some sHit =>
                                          have hSHitPK : sHit.pKeys = pKeys := by simpa using List.find?_some hFS
                                          refine ⟨pm', rm0, hK', if senderHon then .acceptFreshResp else .drKeyResp dk0, ?_⟩
                                          rw [hRichDef]; unfold activeAcceptCore
                                          simp only [assembleState, eq_false hHdrUsed, eq_false hKosk,
                                            eq_false hRepNeg, eq_false hCan, ↓reduceIte, hFK, hFB]
                                          erw [hO]
                                          simp only [eq_false hDhOk, ↓reduceIte, hFirst,
                                            StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                                            StateT.run_pure, bind_assoc, pure_bind,
                                            mem_support_bind_iff, mem_support_pure_iff]
                                          have hMI : dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm0) =
                                              dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0) :=
                                            List.map_congr_left fun s hs => hOldI s hs
                                          have hMR : dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm0) =
                                              dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0) :=
                                            List.map_congr_left fun r hr => hOldR r hr
                                          have hStEq : ({ dst.stBase with
                                              secb := false, opkEntries := opks',
                                              sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0),
                                              respSessions := { respEntry with drKeyReal := dk0, drKeyRand := lookupKey rm0 pKeys } ::
                                                dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0),
                                              usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                              seenTriples := triple' :: dst.stBase.seenTriples,
                                              recvCnt := dst.stBase.recvCnt + 1,
                                              prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } : ActiveCoreState S) =
                                              (assembleState false pm' rm0 dst').1 := by
                                            simp only [assembleState, dst', st', hInitM, m', respEntry, List.map_cons, assembleResp,
                                              Hop4Meta.findRespTag, List.find?_cons, beq_self_eq_true, Option.bind_some, hDk0]
                                            rw [map_assembleResp_cons_meta pm' rm0 dst.stBase.respSessions hSidNotIn, hMI, hMR]
                                          refine ⟨((dk0, pm'.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta),
                                            by simpa only [assembleState, tag, dh1, dh2, dh3, dh4?] using hRichSl, ?_⟩
                                          rw [find?_map_assembleInit_pKeys, hFS]
                                          simp only [Option.map_some, assembleInit, hSHitPK,
                                            mem_support_pure_iff]
                                          simp only [assembleState] at hStEq
                                          exact ⟨lookupKey rm0 pKeys, rfl, by rw [← hStEq]; rfl⟩
                                      | none =>
                                          obtain ⟨drk, hdrk⟩ := support_sampleDRKey96_nonempty
                                          have hPKNm : pKeys ∉ dst.randKeys := fun hPKM => by
                                            rcases (hInv.randKeysMem pKeys).mp hPKM with ⟨s0, hs0, hEq⟩ | ⟨r0, hr0, hEq⟩
                                            · exact absurd (beq_iff_eq.mpr hEq) (by simpa using List.find?_eq_none.mp hFS s0 hs0)
                                            · exact hNoOldRespPK r0 hr0 hEq
                                          have hNoI : ∀ s ∈ dst.stBase.sessions, pKeys ≠ s.pKeys := fun s hs hEq =>
                                            hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inl ⟨s, hs, hEq.symm⟩))
                                          have hNoR : ∀ r ∈ dst.stBase.respSessions, pKeys ≠ r.pKeys := fun r hr hEq =>
                                            hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
                                          refine ⟨pm', (pKeys, drk) :: rm0, hK', if senderHon then .acceptFreshResp else .drKeyResp dk0, ?_⟩
                                          rw [hRichDef]; unfold activeAcceptCore
                                          simp only [assembleState, eq_false hHdrUsed, eq_false hKosk,
                                            eq_false hRepNeg, eq_false hCan, ↓reduceIte, hFK, hFB]
                                          erw [hO]
                                          simp only [eq_false hDhOk, ↓reduceIte, hFirst,
                                            StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                                            StateT.run_pure, bind_assoc, pure_bind,
                                            mem_support_bind_iff, mem_support_pure_iff]
                                          have hMI : dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm0) =
                                              dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0) :=
                                            List.map_congr_left fun s hs => hOldI s hs
                                          have hMR : dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm0) =
                                              dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0) :=
                                            List.map_congr_left fun r hr => hOldR r hr
                                          have hStEq : ({ dst.stBase with
                                              secb := false, opkEntries := opks',
                                              sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0),
                                              respSessions := { respEntry with drKeyReal := dk0, drKeyRand := drk } ::
                                                dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0),
                                              usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                              seenTriples := triple' :: dst.stBase.seenTriples,
                                              recvCnt := dst.stBase.recvCnt + 1,
                                              prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } : ActiveCoreState S) =
                                              (assembleState false pm' ((pKeys, drk) :: rm0) dst').1 := by
                                            simp only [assembleState, dst', st', hInitM, m', respEntry, List.map_cons, assembleResp,
                                              Hop4Meta.findRespTag, List.find?_cons, beq_self_eq_true, Option.bind_some,
                                              lookupKey_cons_self, hDk0]
                                            rw [map_assembleResp_cons_meta pm' ((pKeys, drk) :: rm0) dst.stBase.respSessions hSidNotIn,
                                              map_assembleInit_cons_rand dst.hmeta pKeys drk pm' rm0 dst.stBase.sessions hNoI,
                                              map_assembleResp_cons_rand dst.hmeta pKeys drk pm' rm0 dst.stBase.respSessions hNoR,
                                              hMI, hMR]
                                          refine ⟨((dk0, pm'.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta),
                                            by simpa only [assembleState, tag, dh1, dh2, dh3, dh4?] using hRichSl, ?_⟩
                                          rw [find?_map_assembleInit_pKeys, hFS]
                                          simp only [Option.map_none]
                                          simp only [assembleState] at hStEq
                                          exact ⟨drk, hdrk, by rw [← hStEq]; rfl⟩
                                    exact {
                                      rich := hMkRich dst' hTagsNd'
                                        (fun s hs t ht => hTagsSub t (hInv.initTagsIn s hs t ht))
                                        (fun r hr t ht => by
                                          rcases List.mem_cons.mp hr with rfl | hrOld
                                          · simp only [dst', m', respEntry, Hop4Meta.findRespTag, List.find?_cons, beq_self_eq_true, Option.bind_some, Option.some.injEq] at ht
                                            subst ht; exact hTagIn'
                                          · have hEq : m'.findRespTag r.sid = dst.hmeta.findRespTag r.sid := by
                                              unfold Hop4Meta.findRespTag; simp [m', beq_false_of_ne (hSidNotIn r hrOld)]
                                            exact hTagsSub t (hInv.respTagsIn r hrOld t (hEq.symm.trans ht)))
                                        (by
                                          obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
                                          obtain ⟨pm1, rm1, hK1, r0, hSt1⟩ := hBaseSt pm0 rm0 hpm0 hrm0
                                          exact ⟨pm0, rm0, pm1, rm1, hpm0, hrm0, hK1, r0, hSt1⟩),
                                      prfTagsNd := hTagsNd',
                                      randKeysNd := by
                                        dsimp only [dst', randKeys']
                                        cases hIn : dst.randKeys.any (· == pKeys) with
                                        | true => simp [hInv.randKeysNd]
                                        | false =>
                                            simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
                                            refine ⟨fun hM => ?_, hInv.randKeysNd⟩
                                            have hA : (dst.randKeys.any (· == pKeys)) = true :=
                                              List.any_eq_true.mpr ⟨pKeys, hM, beq_self_eq_true pKeys⟩
                                            rw [hIn] at hA; exact Bool.noConfusion hA,
                                      initTagsIn := fun s hs t ht => hTagsSub t (hInv.initTagsIn s hs t ht),
                                      respTagsIn := fun r hr t ht => by
                                        rcases List.mem_cons.mp hr with rfl | hrOld
                                        · simp only [m', respEntry, Hop4Meta.findRespTag, List.find?_cons, beq_self_eq_true, Option.bind_some, Option.some.injEq] at ht
                                          subst ht; exact hTagIn'
                                        · have hEq : m'.findRespTag r.sid = dst.hmeta.findRespTag r.sid := by
                                            unfold Hop4Meta.findRespTag; simp [m', beq_false_of_ne (hSidNotIn r hrOld)]
                                          exact hTagsSub t (hInv.respTagsIn r hrOld t (hEq.symm.trans ht)),
                                      randKeysMem := fun pk => by
                                        dsimp only [dst', st', randKeys']
                                        cases hIn : dst.randKeys.any (· == pKeys) with
                                        | true =>
                                            have hPKM : pKeys ∈ dst.randKeys := by
                                              rcases List.any_eq_true.mp hIn with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                            simp only [↓reduceIte, hInv.randKeysMem]
                                            constructor
                                            · rintro (hS | ⟨r, hr, h⟩)
                                              · exact Or.inl hS
                                              · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, h⟩
                                            · rintro (hS | ⟨r, hr, h⟩)
                                              · exact Or.inl hS
                                              · rcases List.mem_cons.mp hr with rfl | hr'
                                                · exact (hInv.randKeysMem pk).mp (h ▸ hPKM)
                                                · exact Or.inr ⟨r, hr', h⟩
                                        | false =>
                                            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, hInv.randKeysMem]
                                            constructor
                                            · rintro (rfl | hS | ⟨r, hr, h⟩)
                                              · exact Or.inr ⟨respEntry, Or.inl rfl, rfl⟩
                                              · exact Or.inl hS
                                              · exact Or.inr ⟨r, Or.inr hr, h⟩
                                            · rintro (hS | ⟨r, hr, h⟩)
                                              · exact Or.inr (Or.inl hS)
                                              · rcases hr with rfl | hr'
                                                · exact Or.inl h.symm
                                                · exact Or.inr (Or.inr ⟨r, hr', h⟩),
                                      leakWf := fun p hp => by
                                        obtain ⟨h1, h2⟩ := hLeakWf' p hp
                                        refine ⟨h1, ?_⟩
                                        rcases h2 with hOld | ⟨hTEq, hShF⟩
                                        · rcases (hInv.leakWf p hOld).2 with hS | ⟨r, hr, hT, hB⟩
                                          · exact Or.inl hS
                                          · right; exact ⟨r, List.mem_cons_of_mem _ hr, by
                                              dsimp only [dst', m']; unfold Hop4Meta.findRespTag
                                              simp [beq_false_of_ne (hSidNotIn r hr)]; exact hT, hB⟩
                                        · right; exact ⟨respEntry, List.mem_cons_self, by
                                            dsimp only [dst', m']; unfold Hop4Meta.findRespTag
                                            simp [respEntry, hTEq], Or.inr hShF⟩,
                                      testRealWf := fun p hp => by
                                        obtain ⟨h1, h2⟩ := hInv.testRealWf p hp
                                        refine ⟨hTagsSub p.1 h1, ?_⟩
                                        rcases h2 with hS | ⟨r, hr, hTe, hT⟩
                                        · exact Or.inl hS
                                        · right; exact ⟨r, List.mem_cons_of_mem _ hr, hTe, by
                                            dsimp only [dst', m']; unfold Hop4Meta.findRespTag
                                            simp [beq_false_of_ne (hSidNotIn r hr)]; exact hT⟩,
                                      testRandWf := fun p hp => by
                                        rcases hInv.testRandWf p hp with hS | ⟨r, hr, hTe, hPK⟩
                                        · exact Or.inl hS
                                        · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hTe, hPK⟩,
                                      testedSync := ⟨hInv.testedSync.1, fun r hr hTe => by
                                        rcases List.mem_cons.mp hr with rfl | hrOld
                                        · simp [respEntry] at hTe
                                        · obtain ⟨t, dk, hT, h1, h2⟩ := hInv.testedSync.2 r hrOld hTe
                                          exact ⟨t, dk, by
                                            dsimp only [dst', m']; unfold Hop4Meta.findRespTag
                                            simp [beq_false_of_ne (hSidNotIn r hrOld)]; exact hT, h1, h2⟩⟩ }
                                  -- Branch on `senderHon` (`true` = no leak, `false` = leak via `.drKeyResp dk`)
                                  cases hSH : senderHon with
                                  | true =>
                                      dsimp only [senderHon] at hSH
                                      simp only [StateT.run_bind, StateT.run_lift, StateT.run_get,
                                        StateT.run_set, StateT.run_pure, hSH, ↓reduceIte,
                                        bind_assoc, pure_bind]
                                      let dst' := { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' }
                                      have hInv' := hMkAccInv dst.knownLeak (fun p hp => ⟨hTagsSub p.1 (hInv.leakWf p hp).1, Or.inl hp⟩)
                                      cases hInT : dst.prfTags.any (· == tag) with
                                      | true =>
                                          have hTM : tag ∈ dst.prfTags := by
                                            rcases List.any_eq_true.mp hInT with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                          have hStepT :
                                              (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                  (richEvalSlot { dst.stBase with
                                                      secb := secb,
                                                      sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                      respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                      prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                                    fun ((dk, cache'), m0) =>
                                                      (match (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).find? fun s => s.pKeys == pKeys with
                                                       | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                                        contRich .acceptFreshResp
                                                          { dst.stBase with
                                                            secb := secb, opkEntries := opks',
                                                            sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                            respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                                              dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                            usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                            seenTriples := triple' :: dst.stBase.seenTriples,
                                                            recvCnt := dst.stBase.recvCnt + 1,
                                                            prfCache := cache' }
                                                          { m0 with respMeta := (sid, some tag) :: m0.respMeta }) =ᵈ
                                              (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                                  contRich .acceptFreshResp (assembleState secb pm rm' dst').1 m') := by
                                            refine evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_
                                            have hSl : ∀ rm, (richEvalSlot { dst.stBase with
                                                secb := secb,
                                                sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta =
                                                pure ((lookupKey pm tag, pm.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta) := by
                                              intro rm; unfold richEvalSlot
                                              rw [activeFindPrfCache_of_fillList_mem hpm hTM]; rfl
                                            simp only [hSl, pure_bind]
                                            exact hAccRandComm (some tag) default prfTags' dst.knownLeak pm (lookupKey pm tag) .acceptFreshResp rfl
                                          simp only [respEntry, senderHon, hSH] at hStepT
                                          refine hStepT.trans ?_
                                          have hEqF : (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                              fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                                contRich .acceptFreshResp (assembleState secb pm rm' dst').1 m') =
                                              (fill secb dst' >>= fun (st0, m0) => contRich .acceptFreshResp st0 m0) := by
                                            unfold fill; simp only [dst', prfTags', hInT, ↓reduceIte, bind_assoc, pure_bind]; rfl
                                          rw [hEqF]
                                          simpa only [dst', st', respEntry, senderHon, hSH, prfTags', hInT,
                                            ↓reduceIte] using hCont .acceptFreshResp dst' hD' hInv'
                                      | false =>
                                          have hTNm : tag ∉ dst.prfTags := fun hM => by
                                            have hA : (dst.prfTags.any (· == tag)) = true :=
                                              List.any_eq_true.mpr ⟨tag, hM, beq_self_eq_true tag⟩
                                            rw [hInT] at hA; cases hA
                                          have hNoTI : ∀ s ∈ dst.stBase.sessions, ∀ t', dst.hmeta.findInitTag s.sid = some t' → tag ≠ t' :=
                                            fun s hs t' hF hEq => hTNm (hEq ▸ hInv.initTagsIn s hs t' hF)
                                          have hNoTR : ∀ r ∈ dst.stBase.respSessions, ∀ t', dst.hmeta.findRespTag r.sid = some t' → tag ≠ t' :=
                                            fun r hr t' hF hEq => hTNm (hEq ▸ hInv.respTagsIn r hr t' hF)
                                          have hStepSwap :
                                              (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                  (richEvalSlot { dst.stBase with
                                                      secb := secb,
                                                      sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                      respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                      prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                                    fun ((dk, cache'), m0) =>
                                                      (match (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).find? fun s => s.pKeys == pKeys with
                                                       | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                                        contRich .acceptFreshResp
                                                          { dst.stBase with
                                                            secb := secb, opkEntries := opks',
                                                            sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                            respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                                              dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                            usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                            seenTriples := triple' :: dst.stBase.seenTriples,
                                                            recvCnt := dst.stBase.recvCnt + 1,
                                                            prfCache := cache' }
                                                          { m0 with respMeta := (sid, some tag) :: m0.respMeta }) =ᵈ
                                              ((fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                sampleDRKey96 >>= fun dk => pure ((tag, dk) :: pm)) >>= fun pm' =>
                                                fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                                  contRich .acceptFreshResp (assembleState secb pm' rm' dst').1 m') := by
                                            simp only [bind_assoc, pure_bind]
                                            refine evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_
                                            have hSl : ∀ rm, (richEvalSlot { dst.stBase with
                                                secb := secb,
                                                sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta =
                                                (sampleDRKey96 >>= fun dk =>
                                                  pure ((dk, ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta)) := by
                                              intro rm; unfold richEvalSlot
                                              rw [activeFindPrfCache_of_fillList_not_mem hpm hTNm]; rfl
                                            simp only [hSl, bind_assoc, pure_bind]
                                            refine (evalDistEq_bind_bind_swap (fillList (randKnown secb dst) dst.randKeys) sampleDRKey96 _).trans ?_
                                            refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                                            have hConsEq :
                                                (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                  (match (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).find? fun s => s.pKeys == pKeys with
                                                   | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                                    contRich .acceptFreshResp
                                                      { dst.stBase with
                                                        secb := secb, opkEntries := opks',
                                                        sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                        respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                                          dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                        usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                        seenTriples := triple' :: dst.stBase.seenTriples,
                                                        recvCnt := dst.stBase.recvCnt + 1,
                                                        prfCache := ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2)) } m') =
                                                (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                  (match (dst.stBase.sessions.map (assembleInit dst.hmeta ((tag, dk) :: pm) rm)).find? fun s => s.pKeys == pKeys with
                                                   | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                                    contRich .acceptFreshResp
                                                      { dst.stBase with
                                                        secb := secb, opkEntries := opks',
                                                        sessions := dst.stBase.sessions.map (assembleInit dst.hmeta ((tag, dk) :: pm) rm),
                                                        respSessions := { respEntry with drKeyReal := lookupKey ((tag, dk) :: pm) tag, drKeyRand := drk } ::
                                                          dst.stBase.respSessions.map (assembleResp dst.hmeta ((tag, dk) :: pm) rm),
                                                        usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                        seenTriples := triple' :: dst.stBase.seenTriples,
                                                        recvCnt := dst.stBase.recvCnt + 1,
                                                        prfCache := ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2)) } m') := by
                                              refine bind_congr fun rm => ?_
                                              rw [lookupKey_cons_self,
                                                map_assembleInit_cons_prf dst.hmeta tag dk pm rm dst.stBase.sessions hNoTI,
                                                map_assembleResp_cons_prf dst.hmeta tag dk pm rm dst.stBase.respSessions hNoTR]
                                            rw [hConsEq]
                                            exact hAccRandComm (some tag) default prfTags' dst.knownLeak ((tag, dk) :: pm)
                                              (lookupKey ((tag, dk) :: pm) tag) .acceptFreshResp rfl
                                          simp only [respEntry, senderHon, hSH] at hStepSwap
                                          refine hStepSwap.trans ?_
                                          refine ((fillList_cons_fresh (prfKnown secb dst) tag dst.prfTags
                                            (hPrfNotKnown tag hTNm)).symm.bind_left _).trans ?_
                                          have hEqF : (fillList (prfKnown secb dst) (tag :: dst.prfTags) >>= fun pm' =>
                                              fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                                contRich .acceptFreshResp (assembleState secb pm' rm' dst').1 m') =
                                              (fill secb dst' >>= fun (st0, m0) => contRich .acceptFreshResp st0 m0) := by
                                            unfold fill; simp only [dst', prfTags', hInT, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]; rfl
                                          rw [hEqF]
                                          simpa only [dst', st', respEntry, senderHon, hSH, prfTags', hInT,
                                            Bool.false_eq_true, ↓reduceIte] using hCont .acceptFreshResp dst' hD' hInv'
                                  | false =>
                                      dsimp only [senderHon] at hSH
                                      have hD'F : isDeadRich st' m' = false := hD'
                                      simp only [st', respEntry, opks', uOpk', uNoOpk', triple', pKeys, opkP8?, m',
                                        tag, dh1, dh2, dh3, dh4?, senderHon, hSH] at hD'F
                                      simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
                                        hSH, hD'F, Bool.false_eq_true, ↓reduceIte,
                                        bind_assoc, pure_bind]
                                      cases hKL : dst.knownLeak.find? fun p => p.1 == tag with
                                      | some pL =>
                                          rcases pL with ⟨tL, dkL⟩
                                          have htLEq : tL = tag := by simpa using List.find?_some hKL
                                          subst htLEq
                                          have hTM : tag ∈ dst.prfTags := (hInv.leakWf (tag, dkL) (List.mem_of_find?_eq_some hKL)).1
                                          have hInT : (dst.prfTags.any (· == tag)) = true :=
                                            List.any_eq_true.mpr ⟨tag, hTM, beq_self_eq_true tag⟩
                                          have hPrfKHit : (prfKnown secb dst).find? (fun p => p.1 == tag) = some (tag, dkL) := by
                                            unfold prfKnown; cases secb
                                            · exact hKL
                                            · exact find?_append_eq_of_left_some hKL
                                          let dst' := { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' }
                                          have hInv' := hMkAccInv dst.knownLeak (fun p hp => ⟨hTagsSub p.1 (hInv.leakWf p hp).1, Or.inl hp⟩)
                                          have hStepKL :
                                              (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                  (richEvalSlot { dst.stBase with
                                                      secb := secb,
                                                      sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                      respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                      prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                                    fun ((dk, cache'), m0) =>
                                                      (match (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).find? fun s => s.pKeys == pKeys with
                                                       | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                                        contRich (.drKeyResp dk)
                                                          { dst.stBase with
                                                            secb := secb, opkEntries := opks',
                                                            sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                            respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                                              dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                            usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                            seenTriples := triple' :: dst.stBase.seenTriples,
                                                            recvCnt := dst.stBase.recvCnt + 1,
                                                            prfCache := cache' }
                                                          { m0 with respMeta := (sid, some tag) :: m0.respMeta }) =ᵈ
                                              (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                                  contRich (.drKeyResp dkL) (assembleState secb pm rm' dst').1 m') := by
                                            refine evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_
                                            have hLk : lookupKey pm tag = dkL :=
                                              lookupKey_of_find?_some (fillList_find?_of_known hpm hTM hPrfKHit)
                                            have hSl : ∀ rm, (richEvalSlot { dst.stBase with
                                                secb := secb,
                                                sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta =
                                                pure ((lookupKey pm tag, pm.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta) := by
                                              intro rm; unfold richEvalSlot
                                              rw [activeFindPrfCache_of_fillList_mem hpm hTM]; rfl
                                            simp only [hSl, pure_bind, hLk]
                                            simpa only [hLk] using
                                              hAccRandComm (some tag) default prfTags' dst.knownLeak pm dkL (.drKeyResp dkL) hLk.symm
                                          simp only [respEntry, senderHon, hSH] at hStepKL
                                          refine hStepKL.trans ?_
                                          have hEqF : (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                              fillList (randKnown secb dst') dst'.randKeys >>= fun rm' =>
                                                contRich (.drKeyResp dkL) (assembleState secb pm rm' dst').1 m') =
                                              (fill secb dst' >>= fun (st0, m0) => contRich (.drKeyResp dkL) st0 m0) := by
                                            unfold fill; simp only [dst', prfTags', hInT, ↓reduceIte, bind_assoc, pure_bind]; rfl
                                          rw [hEqF]
                                          simp only [pure_bind]
                                          simpa only [dst', st', respEntry, senderHon, hSH] using
                                            hCont (.drKeyResp dkL) dst' hD' hInv'
                                      | none =>
                                          dsimp only
                                          simp only [bind_assoc, pure_bind]
                                          have hNotTR : dst.knownTestReal.find? (fun p => p.1 == tag) = none := by
                                            rw [List.find?_eq_none]
                                            rintro ⟨pt, pdk⟩ hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                                            have hTInfo := (hInv.testRealWf (tag, pdk) hp).2
                                            have hD'' : isDeadRich st' m' = false := hD'
                                            unfold isDeadRich at hD''
                                            simp only [Bool.or_eq_false_iff, List.any_eq_false] at hD''
                                            rcases hTInfo with ⟨sT, hsT, hTestST, hTagST⟩ | ⟨rT, hrT, hTestRT, hTagRT⟩
                                            · have hK0 := Bool.eq_false_iff.mpr (hD''.1.2 sT hsT)
                                              simp only [hTestST, Bool.true_and, Bool.or_eq_false_iff,
                                                List.any_eq_false] at hK0
                                              have hInitT : m'.findInitTag sT.sid = dst.hmeta.findInitTag sT.sid := rfl
                                              have hK2 := Bool.eq_false_iff.mpr (hK0.2 respEntry List.mem_cons_self)
                                              rw [hInitT, hTagST] at hK2
                                              simp [m', Hop4Meta.findRespTag, respEntry, senderHon, hSH] at hK2
                                            · -- `rT` and `respEntry` share `tag`, impossible by `resp_tag_inj`!
                                              have hInv0 := hMkAccInv dst.knownLeak (fun p hp => ⟨hTagsSub p.1 (hInv.leakWf p hp).1, Or.inl hp⟩)
                                              obtain ⟨pm0, rm0, _, _, hR'⟩ := hInv0.baseRich
                                              have hTagRT' : m'.findRespTag rT.sid = some tag := by
                                                unfold Hop4Meta.findRespTag; simp [m', beq_false_of_ne (hSidNotIn rT hrT)]; exact hTagRT
                                              have hTagNew' : m'.findRespTag sid = some tag := by
                                                unfold Hop4Meta.findRespTag; simp [m']
                                              have hEqR := resp_tag_inj hP hR'
                                                (List.mem_cons_of_mem _ (List.mem_map_of_mem hrT))
                                                List.mem_cons_self hTagRT' hTagNew'
                                              exact hSidNotIn rT hrT (by simpa [assembleResp, respEntry] using (congrArg ActiveRespSess.sid hEqR).symm)
                                          have hPrfKNone : (prfKnown secb dst).find? (fun p => p.1 == tag) = none := by
                                            unfold prfKnown; cases secb
                                            · simp only [Bool.false_eq_true, ↓reduceIte, hKL]
                                            · simp only [↓reduceIte, find?_append_eq_of_left_none hKL, hNotTR]
                                          have hConsKnown : ∀ dk, (tag, dk) :: prfKnown secb dst =
                                              prfKnown secb { dst with
                                                stBase := st', hmeta := m', prfTags := prfTags',
                                                randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak } := by
                                            intro dk; unfold prfKnown; cases secb <;> rfl
                                          cases hInT : dst.prfTags.any (· == tag) with
                                          | true =>
                                              have hTM : tag ∈ dst.prfTags := by
                                                rcases List.any_eq_true.mp hInT with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx
                                              have hPull :
                                                  (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                    fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                      (richEvalSlot { dst.stBase with
                                                          secb := secb,
                                                          sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                          respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                          prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                                        fun ((dk, cache'), m0) =>
                                                          (match (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).find? fun s => s.pKeys == pKeys with
                                                           | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                                            contRich (.drKeyResp dk)
                                                              { dst.stBase with
                                                                secb := secb, opkEntries := opks',
                                                                sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                                respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                                                  dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                                usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                                seenTriples := triple' :: dst.stBase.seenTriples,
                                                                recvCnt := dst.stBase.recvCnt + 1,
                                                                prfCache := cache' }
                                                              { m0 with respMeta := (sid, some tag) :: m0.respMeta }) =ᵈ
                                                  ((fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                    pure (lookupKey pm tag, pm)) >>= fun (dk, pm) =>
                                                    fillList (randKnown secb { dst with
                                                      stBase := st', hmeta := m', prfTags := prfTags',
                                                      randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }) randKeys' >>= fun rm' =>
                                                      contRich (.drKeyResp dk)
                                                        (assembleState secb pm rm' { dst with
                                                          stBase := st', hmeta := m', prfTags := prfTags',
                                                          randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }).1 m') := by
                                                simp only [bind_assoc, pure_bind]
                                                refine evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_
                                                have hSl : ∀ rm, (richEvalSlot { dst.stBase with
                                                    secb := secb,
                                                    sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                    respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                    prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta =
                                                    pure ((lookupKey pm tag, pm.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta) := by
                                                  intro rm; unfold richEvalSlot
                                                  rw [activeFindPrfCache_of_fillList_mem hpm hTM]; rfl
                                                simp only [hSl, pure_bind]
                                                exact hAccRandComm (some tag) default prfTags' ((tag, lookupKey pm tag) :: dst.knownLeak)
                                                  pm (lookupKey pm tag) (.drKeyResp (lookupKey pm tag)) rfl
                                              simp only [respEntry, senderHon, hSH] at hPull
                                              refine hPull.trans ?_
                                              refine ((fillList_update_known (prfKnown secb dst) dst.prfTags
                                                hInv.prfTagsNd tag hTM hPrfKNone).bind_left _).trans ?_
                                              simp only [bind_assoc, pure_bind]
                                              refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                                              let dst' := { dst with
                                                stBase := st', hmeta := m', prfTags := prfTags',
                                                randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }
                                              have hInv' := hMkAccInv ((tag, dk) :: dst.knownLeak) fun p hp => by
                                                rcases List.mem_cons.mp hp with rfl | hOld
                                                · exact ⟨hTagIn', Or.inr ⟨rfl, hSH⟩⟩
                                                · exact ⟨hTagsSub p.1 (hInv.leakWf p hOld).1, Or.inl hOld⟩
                                              have hEqF : (fillList ((tag, dk) :: prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                  fillList (randKnown secb dst') randKeys' >>= fun rm' =>
                                                    contRich (.drKeyResp dk) (assembleState secb pm rm' dst').1 m') =
                                                  (fill secb dst' >>= fun (st0, m0) => contRich (.drKeyResp dk) st0 m0) := by
                                                unfold fill; rw [hConsKnown dk]; simp only [dst', prfTags', hInT, ↓reduceIte, bind_assoc, pure_bind]; rfl
                                              rw [hEqF]
                                              simpa only [dst', st', respEntry, senderHon, hSH, prfTags', hInT,
                                                ↓reduceIte] using hCont (.drKeyResp dk) dst' hD' hInv'
                                          | false =>
                                              have hTNm : tag ∉ dst.prfTags := fun hM => by
                                                have hA : (dst.prfTags.any (· == tag)) = true :=
                                                  List.any_eq_true.mpr ⟨tag, hM, beq_self_eq_true tag⟩
                                                rw [hInT] at hA; cases hA
                                              have hNoTI : ∀ s ∈ dst.stBase.sessions, ∀ t', dst.hmeta.findInitTag s.sid = some t' → tag ≠ t' :=
                                                fun s hs t' hF hEq => hTNm (hEq ▸ hInv.initTagsIn s hs t' hF)
                                              have hNoTR : ∀ r ∈ dst.stBase.respSessions, ∀ t', dst.hmeta.findRespTag r.sid = some t' → tag ≠ t' :=
                                                fun r hr t' hF hEq => hTNm (hEq ▸ hInv.respTagsIn r hr t' hF)
                                              have hSwap1 :
                                                  (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                                    fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                      (richEvalSlot { dst.stBase with
                                                          secb := secb,
                                                          sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                          respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                          prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                                        fun ((dk, cache'), m0) =>
                                                          (match (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).find? fun s => s.pKeys == pKeys with
                                                           | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                                            contRich (.drKeyResp dk)
                                                              { dst.stBase with
                                                                secb := secb, opkEntries := opks',
                                                                sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                                respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                                                  dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                                usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                                seenTriples := triple' :: dst.stBase.seenTriples,
                                                                recvCnt := dst.stBase.recvCnt + 1,
                                                                prfCache := cache' }
                                                              { m0 with respMeta := (sid, some tag) :: m0.respMeta }) =ᵈ
                                                  (sampleDRKey96 >>= fun dk =>
                                                    (fillList (prfKnown secb dst) dst.prfTags >>= fun pm => pure ((tag, dk) :: pm)) >>= fun pm' =>
                                                      fillList (randKnown secb { dst with
                                                        stBase := st', hmeta := m', prfTags := prfTags',
                                                        randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }) randKeys' >>= fun rm' =>
                                                        contRich (.drKeyResp dk)
                                                          (assembleState secb pm' rm' { dst with
                                                            stBase := st', hmeta := m', prfTags := prfTags',
                                                            randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }).1 m') := by
                                                have hInner : ∀ pm ∈ support (fillList (prfKnown secb dst) dst.prfTags),
                                                    (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                      (richEvalSlot { dst.stBase with
                                                          secb := secb,
                                                          sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                          respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                          prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta >>=
                                                        fun ((dk, cache'), m0) =>
                                                          (match (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).find? fun s => s.pKeys == pKeys with
                                                           | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                                            contRich (.drKeyResp dk)
                                                              { dst.stBase with
                                                                secb := secb, opkEntries := opks',
                                                                sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                                respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                                                  dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                                usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                                seenTriples := triple' :: dst.stBase.seenTriples,
                                                                recvCnt := dst.stBase.recvCnt + 1,
                                                                prfCache := cache' }
                                                              { m0 with respMeta := (sid, some tag) :: m0.respMeta }) =ᵈ
                                                    (sampleDRKey96 >>= fun dk =>
                                                      fillList (randKnown secb { dst with
                                                        stBase := st', hmeta := m', prfTags := prfTags',
                                                        randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }) randKeys' >>= fun rm' =>
                                                        contRich (.drKeyResp dk)
                                                          (assembleState secb ((tag, dk) :: pm) rm' { dst with
                                                            stBase := st', hmeta := m', prfTags := prfTags',
                                                            randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }).1 m') := by
                                                  intro pm hpm
                                                  have hSl : ∀ rm, (richEvalSlot { dst.stBase with
                                                      secb := secb,
                                                      sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                      respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                      prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } tag).run dst.hmeta =
                                                      (sampleDRKey96 >>= fun dk =>
                                                        pure ((dk, ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta)) := by
                                                    intro rm; unfold richEvalSlot
                                                    rw [activeFindPrfCache_of_fillList_not_mem hpm hTNm]; rfl
                                                  simp only [hSl, bind_assoc, pure_bind]
                                                  refine (evalDistEq_bind_bind_swap (fillList (randKnown secb dst) dst.randKeys) sampleDRKey96 _).trans ?_
                                                  refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                                                  have hConsEq :
                                                      (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                        (match (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).find? fun s => s.pKeys == pKeys with
                                                         | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                                          contRich (.drKeyResp dk)
                                                            { dst.stBase with
                                                              secb := secb, opkEntries := opks',
                                                              sessions := dst.stBase.sessions.map (assembleInit dst.hmeta pm rm),
                                                              respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                                                dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm),
                                                              usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                              seenTriples := triple' :: dst.stBase.seenTriples,
                                                              recvCnt := dst.stBase.recvCnt + 1,
                                                              prfCache := ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2)) } m') =
                                                      (fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                                        (match (dst.stBase.sessions.map (assembleInit dst.hmeta ((tag, dk) :: pm) rm)).find? fun s => s.pKeys == pKeys with
                                                         | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                                                          contRich (.drKeyResp dk)
                                                            { dst.stBase with
                                                              secb := secb, opkEntries := opks',
                                                              sessions := dst.stBase.sessions.map (assembleInit dst.hmeta ((tag, dk) :: pm) rm),
                                                              respSessions := { respEntry with drKeyReal := lookupKey ((tag, dk) :: pm) tag, drKeyRand := drk } ::
                                                                dst.stBase.respSessions.map (assembleResp dst.hmeta ((tag, dk) :: pm) rm),
                                                              usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                                                              seenTriples := triple' :: dst.stBase.seenTriples,
                                                              recvCnt := dst.stBase.recvCnt + 1,
                                                              prfCache := ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2)) } m') := by
                                                    refine bind_congr fun rm => ?_
                                                    rw [lookupKey_cons_self,
                                                      map_assembleInit_cons_prf dst.hmeta tag dk pm rm dst.stBase.sessions hNoTI,
                                                      map_assembleResp_cons_prf dst.hmeta tag dk pm rm dst.stBase.respSessions hNoTR]
                                                  rw [hConsEq]
                                                  exact hAccRandComm (some tag) default prfTags' ((tag, dk) :: dst.knownLeak)
                                                    ((tag, dk) :: pm) (lookupKey ((tag, dk) :: pm) tag) (.drKeyResp dk) rfl
                                                refine (evalDistEq_bind_right_of_mem_support _ hInner).trans ?_
                                                refine (evalDistEq_bind_bind_swap (fillList (prfKnown secb dst) dst.prfTags) sampleDRKey96 _).trans ?_
                                                simp only [bind_assoc, pure_bind]; rfl
                                              simp only [respEntry, senderHon, hSH] at hSwap1
                                              refine hSwap1.trans ?_
                                              refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                                              refine ((fillList_cons_known (prfKnown secb dst) tag dk dst.prfTags hTNm).symm.bind_left _).trans ?_
                                              let dst' := { dst with
                                                stBase := st', hmeta := m', prfTags := prfTags',
                                                randKeys := randKeys', knownLeak := (tag, dk) :: dst.knownLeak }
                                              have hInv' := hMkAccInv ((tag, dk) :: dst.knownLeak) fun p hp => by
                                                rcases List.mem_cons.mp hp with rfl | hOld
                                                · exact ⟨hTagIn', Or.inr ⟨rfl, hSH⟩⟩
                                                · exact ⟨hTagsSub p.1 (hInv.leakWf p hOld).1, Or.inl hOld⟩
                                              have hEqF : (fillList ((tag, dk) :: prfKnown secb dst) (tag :: dst.prfTags) >>= fun pm' =>
                                                  fillList (randKnown secb dst') randKeys' >>= fun rm' =>
                                                    contRich (.drKeyResp dk) (assembleState secb pm' rm' dst').1 m') =
                                                  (fill secb dst' >>= fun (st0, m0) => contRich (.drKeyResp dk) st0 m0) := by
                                                unfold fill; rw [hConsKnown dk]; simp only [dst', prfTags', hInT, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]; rfl
                                              rw [hEqF]
                                              simpa only [dst', st', respEntry, senderHon, hSH, prfTags', hInT,
                                                Bool.false_eq_true, ↓reduceIte] using hCont (.drKeyResp dk) dst' hD' hInv'
  -- Dispatch on all 14 queries!
  have hRunIte : ∀ {α : Type} (c : Prop) [Decidable c] (a b : StateT (Hop4Meta S) ProbComp α) (s : Hop4Meta S),
      (if c then a else b).run s = if c then a.run s else b.run s := by
    intro _ c _ a b s; split_ifs <;> rfl
  cases q with
  | initPrin u =>
      simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState, hRunIte,
        StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
      split_ifs with hDup
      · simp only [pure_bind]
        exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
      · simp only [bind_assoc, pure_bind]
        refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
          evalDistEq_bind_bind_swap (fillList (randKnown secb dst) dst.randKeys) sampleBytes32 _).trans ?_
        refine (evalDistEq_bind_bind_swap (fillList (prfKnown secb dst) dst.prfTags) sampleBytes32 _).trans ?_
        refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun sk hSk => ?_
        let dst' := { dst with stBase := { dst.stBase with
          principals := (u.val, ⟨sk, P.x25519Base sk, P.pow8 (P.x25519Base sk), false⟩) :: dst.stBase.principals } }
        have hInv' : DefInv P M_send dst' := { hInv with
          rich := hMkRich dst' hInv.prfTagsNd hInv.initTagsIn hInv.respTagsIn (by
            obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
            refine ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0, .initPrinResp (P.x25519Base sk) (P.x25519Base sk), ?_⟩
            simp only [dst', activePrfRichStep, activeDispatch, assembleState, hDup, Bool.false_eq_true, ↓reduceIte,
              StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
              mem_support_bind_iff, mem_support_pure_iff]
            exact ⟨sk, hSk, rfl⟩) }
        exact evalDistEq_fill_nochange (fun _ => hInv') hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
  | corruptIK u =>
      simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState,
        bind_assoc, pure_bind]
      cases hFU : dst.stBase.principals.find? fun p => p.1 == u.val with
      | none =>
          simp only [StateT.run_pure, pure_bind]
          exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
      | some hit =>
          simp only [StateT.run_pure, pure_bind]
          let dst' := { dst with stBase := { dst.stBase with
            principals := dst.stBase.principals.map fun (p : Nat × ActiveEval.ActivePrin) =>
              if p.1 == u.val then (p.1, { p.2 with corrupted := true }) else p } }
          have hInv' : DefInv P M_send dst' := { hInv with
            rich := hMkRich dst' hInv.prfTagsNd hInv.initTagsIn hInv.respTagsIn (by
              obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
              refine ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0, .corrResp hit.2.secIKA0 hit.2.secIKA0, ?_⟩
              simp [dst', activePrfRichStep, activeDispatch, assembleState, hFU]) }
          exact evalDistEq_fill_nochange (fun _ => hInv') hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
  | genSPK u j =>
      simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState, hRunIte,
        StateT.run_pure, bind_assoc, pure_bind]
      split_ifs with hDup
      · simp only [pure_bind]
        exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
      · cases hFU : dst.stBase.principals.find? fun p => p.1 == u.val with
        | none =>
            simp only [StateT.run_pure, pure_bind]
            exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
        | some uPair =>
            rcases uPair with ⟨uIdx, uEntry⟩
            simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
              bind_assoc, pure_bind]
            -- Swap all 5 independent samples (`spkSk`, `rSpk`, `pqKp`, `slots`, `rPq`) outside `fillList`s!
            have hSwapAll : ∀ {α : Type} (mx : ProbComp α) (f : List (ActiveTag × DRKey) → List (ActivePKeys × DRKey) → α → ProbComp (Option Bool)),
                (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                  fillList (randKnown secb dst) dst.randKeys >>= fun rm => mx >>= fun a => f pm rm a) =ᵈ
                (mx >>= fun a => fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                  fillList (randKnown secb dst) dst.randKeys >>= fun rm => f pm rm a) := fun mx f =>
              (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                evalDistEq_bind_bind_swap (fillList (randKnown secb dst) dst.randKeys) mx _).trans
              (evalDistEq_bind_bind_swap (fillList (prfKnown secb dst) dst.prfTags) mx _)
            refine (hSwapAll sampleBytes32 _).trans (evalDistEq_bind_right_of_mem_support _ fun spkSk hSpkSk => ?_)
            refine (hSwapAll sampleRandom64 _).trans (evalDistEq_bind_right_of_mem_support _ fun rSpk hRSpk => ?_)
            refine (hSwapAll (sampleKemKeyGen P) _).trans (evalDistEq_bind_right_of_mem_support _ fun (pqPk, pqSk) hPq => ?_)
            refine (hSwapAll (genNormalSlotsLean P M_send pqPk) _).trans (evalDistEq_bind_right_of_mem_support _ fun slots hSl => ?_)
            refine (hSwapAll sampleRandom64 _).trans (evalDistEq_bind_right_of_mem_support _ fun rPq hRPq => ?_)
            let dupPk := dst.stBase.spkBundles.any fun p => p.2.pqPk == pqPk
            let bEntry : ActiveSpk :=
              { bIdx := dst.stBase.spkCnt, spkSk, spkPk := P.x25519Base spkSk,
                spkPkP8 := P.pow8 (P.x25519Base spkSk), pqSk, pqPk, revealed := false, revSlots := slots }
            let dst' := { dst with
              stBase := { dst.stBase with spkBundles := ((u.val, j.val), bEntry) :: dst.stBase.spkBundles, spkCnt := dst.stBase.spkCnt + 1 },
              hmeta := { dst.hmeta with badPk := dst.hmeta.badPk || dupPk } }
            let buOut : PreKeyBundleInput :=
              { ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := P.x25519Base spkSk,
                spkSig := P.sigSign uEntry.secIKA0 (SignalPqxdh.encodeEC (P.x25519Base spkSk)) rSpk,
                opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqPk,
                pqspkSig := P.sigSign uEntry.secIKA0 (SignalPqxdh.encodeKEM pqPk) rPq }
            have hInv' : DefInv P M_send dst' := { hInv with
              rich := hMkRich dst' hInv.prfTagsNd hInv.initTagsIn hInv.respTagsIn (by
                obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
                refine ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0, .bundleResp buOut, ?_⟩
                simp only [dst', bEntry, dupPk, buOut, activePrfRichStep, activeDispatch, assembleState,
                  hDup, Bool.false_eq_true, ↓reduceIte, hFU, StateT.run_bind, StateT.run_lift,
                  StateT.run_get, StateT.run_set, StateT.run_pure, bind_assoc,
                  pure_bind, mem_support_bind_iff, mem_support_pure_iff]
                exact ⟨spkSk, hSpkSk, rSpk, hRSpk, (pqPk, pqSk), hPq, slots, hSl, rPq, hRPq, rfl⟩) }
            exact evalDistEq_fill_nochange (fun _ => hInv') hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
  | genOPK u j o =>
      simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState, hRunIte,
        StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
      split_ifs with hDup
      · simp only [pure_bind]
        exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
      · simp only [bind_assoc, pure_bind]
        refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
          evalDistEq_bind_bind_swap (fillList (randKnown secb dst) dst.randKeys) sampleBytes32 _).trans ?_
        refine (evalDistEq_bind_bind_swap (fillList (prfKnown secb dst) dst.prfTags) sampleBytes32 _).trans ?_
        refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun sk hSk => ?_
        let dst' := { dst with stBase := { dst.stBase with
          opkEntries := ((u.val, j.val, o.val), ⟨sk, P.x25519Base sk, P.pow8 (P.x25519Base sk), false⟩) :: dst.stBase.opkEntries } }
        have hInv' : DefInv P M_send dst' := { hInv with
          rich := hMkRich dst' hInv.prfTagsNd hInv.initTagsIn hInv.respTagsIn (by
            obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
            refine ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0, .pkResp (P.x25519Base sk), ?_⟩
            simp only [dst', activePrfRichStep, activeDispatch, assembleState, hDup, Bool.false_eq_true, ↓reduceIte,
              StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
              mem_support_bind_iff, mem_support_pure_iff]
            exact ⟨sk, hSk, rfl⟩) }
        exact evalDistEq_fill_nochange (fun _ => hInv') hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
  | initiateOPK u i bu => exact hInitStep true (.sendOPK u i) u bu rfl (fun _ _ => rfl) rfl
  | initiateNoOPK u i bu => exact hInitStep false (.sendNoOPK u i) u bu rfl (fun _ _ => rfl) rfl
  | acceptOPK k j o hdr =>
      refine hAccStep true (.recvOPK k j o) k j o.val hdr rfl ?_ (fun _ _ => rfl) rfl
      by_cases hM : SessionId.recvOPK k j o ∈ dst.stBase.respSessions.map (·.sid)
      · right
        obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
        rcases List.mem_map.mp hM with ⟨r, hr, hEq⟩
        have hU := (hR0.respUsed _ (List.mem_map_of_mem hr)).1 k j o hEq
        exact List.any_eq_true.mpr ⟨(k.val, j.val, o.val), hU, by simp⟩
      · left; exact hM
  | acceptNoOPK k j l hdr =>
      refine hAccStep false (.recvNoOPK k j l) k j l.val hdr rfl ?_ (fun _ _ => rfl) rfl
      by_cases hM : SessionId.recvNoOPK k j l ∈ dst.stBase.respSessions.map (·.sid)
      · right
        obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
        rcases List.mem_map.mp hM with ⟨r, hr, hEq⟩
        have hU := (hR0.respUsed _ (List.mem_map_of_mem hr)).2 k j l hEq
        exact List.any_eq_true.mpr ⟨(k.val, j.val, l.val), hU, by simp⟩
      · left; exact hM
  | testSession sid =>
      simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState,
        bind_assoc, pure_bind, find?_map_assembleInit_sid, find?_map_assembleResp_sid]
      cases hFI : dst.stBase.sessions.find? fun s => s.sid == sid with
      | some e =>
          have heMem := List.mem_of_find?_eq_some hFI
          have heSid : e.sid = sid := by simpa using List.find?_some hFI
          simp only [Option.map_some, assembleInit, hRunIte, StateT.run_pure]
          by_cases hCond : (e.fresh && !e.tested && !e.revealed) = true
          · simp only [hCond, ↓reduceIte, pure_bind]
            have hCondT : e.fresh = true ∧ e.tested = false ∧ e.revealed = false := by
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
              exact ⟨hCond.1.1, hCond.1.2, hCond.2⟩
            let st' := { dst.stBase with sessions := dst.stBase.sessions.map fun (s : ActiveInitSess S) =>
              if s.sid == sid then { s with tested := true } else s }
            have hMapEq : ∀ pm rm,
                (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).map
                  (fun s => if s.sid == sid then { s with tested := true } else s) =
                st'.sessions.map (assembleInit dst.hmeta pm rm) := fun pm rm => by
              rw [List.map_map, List.map_map]; congr 1; funext s
              simp only [Function.comp_def, assembleInit]; by_cases hS : s.sid == sid <;> simp [hS]
            simp only [hMapEq]
            cases hD' : isDeadRich st' dst.hmeta with
            | true =>
                simp only [↓reduceIte, pure_bind]
                rw [hDeadDef _ _ hD']
                refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                  (evalDistEq_bind_right_of_mem_support _ fun rm _ => by
                    rw [hDeadRich _ _ _ (by
                      change isDeadRich (assembleState secb pm rm { dst with stBase := st' }).1
                        (assembleState secb pm rm { dst with stBase := st' }).2 = true
                      rw [isDeadRich_assembleState]; exact hD')]).trans
                    (evalDistEq_bind_const _ _)).trans (evalDistEq_bind_const _ _)
            | false =>
                -- Extract `e.pqspkHon = true` and `dst.hmeta.findInitTag e.sid = some t` from `hD' = false`!
                have hETagSome : ∃ t, dst.hmeta.findInitTag e.sid = some t := by
                  unfold isDeadRich at hD'
                  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hD'
                  have heIn : { e with tested := true } ∈ st'.sessions :=
                    List.mem_map.mpr ⟨e, heMem, by simp [heSid]⟩
                  have hK := Bool.eq_false_iff.mpr (hD'.1.2 _ heIn)
                  simp only [Bool.true_and, Bool.or_eq_false_iff] at hK
                  cases hT : dst.hmeta.findInitTag e.sid with
                  | none => simp [hT] at hK
                  | some t => exact ⟨t, rfl⟩
                have hEPqHon : e.pqspkHon = true := by
                  unfold isDeadRich at hD'
                  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hD'
                  have heIn : { e with tested := true } ∈ st'.sessions :=
                    List.mem_map.mpr ⟨e, heMem, by simp [heSid]⟩
                  have hK := Bool.eq_false_iff.mpr (hD'.1.2 _ heIn)
                  simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hK
                  exact hK.1.1.1.2
                rcases hETagSome with ⟨t, ht⟩
                have htMem : t ∈ dst.prfTags := hInv.initTagsIn e heMem t ht
                have hPKMem : e.pKeys ∈ dst.randKeys := (hInv.randKeysMem e.pKeys).mpr (Or.inl ⟨e, heMem, rfl⟩)
                have hNotLeak : dst.knownLeak.find? (fun p => p.1 == t) = none := by
                  rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                  obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                  rcases (hInv.leakWf p hp).2 with ⟨sL, hsL, hTagSL, hBadSL⟩ | ⟨rL, hrL, hTagRL, hBadRL⟩
                  · have hEqS := init_tag_inj hR0 hNoDh2 (List.mem_map_of_mem hsL) (List.mem_map_of_mem heMem) hTagSL ht
                    have hFr : sL.fresh = e.fresh := by simpa [assembleInit] using congrArg ActiveInitSess.fresh hEqS
                    have hRv : sL.revealed = e.revealed := by simpa [assembleInit] using congrArg ActiveInitSess.revealed hEqS
                    rcases hBadSL with h1 | h2
                    · simp [hCondT.2.2, hRv] at h1
                    · simp [hCondT.1, hFr] at h2
                  · unfold isDeadRich at hD'; simp only [Bool.or_eq_false_iff, List.any_eq_false] at hD'
                    have heIn : { e with tested := true } ∈ st'.sessions :=
                      List.mem_map.mpr ⟨e, heMem, by simp [heSid]⟩
                    have hK := Bool.eq_false_iff.mpr (hD'.1.2 _ heIn)
                    simp only [Bool.true_and, Bool.or_eq_false_iff, List.any_eq_false] at hK
                    have hK2 := Bool.eq_false_iff.mpr (hK.2 rL hrL)
                    simp only [hTagRL, ht, beq_self_eq_true, Bool.true_or, Bool.true_and,
                      Bool.or_eq_false_iff, Bool.not_eq_false'] at hK2
                    rcases hBadRL with h1 | h2
                    · simp [hK2] at h1
                    · simp [hK2] at h2
                have hMkTestInv : ∀ (ktr' : List (ActiveTag × DRKey)) (kr' : List (ActivePKeys × DRKey)) (dk : DRKey),
                    (∀ p ∈ ktr', p ∈ dst.knownTestReal ∨ p = (t, dk)) →
                    (∀ p ∈ kr', p ∈ dst.knownTestRand ∨ p = (e.pKeys, dk)) →
                    (∀ s ∈ st'.sessions, s.tested = true →
                      ∃ t0 dk0, dst.hmeta.findInitTag s.sid = some t0 ∧
                        ktr'.find? (fun p => p.1 == t0) = some (t0, dk0) ∧
                        kr'.find? (fun p => p.1 == s.pKeys) = some (s.pKeys, dk0)) →
                    (∀ r ∈ st'.respSessions, r.tested = true →
                      ∃ t0 dk0, dst.hmeta.findRespTag r.sid = some t0 ∧
                        ktr'.find? (fun p => p.1 == t0) = some (t0, dk0) ∧
                        kr'.find? (fun p => p.1 == r.pKeys) = some (r.pKeys, dk0)) →
                    DefInv P M_send { dst with stBase := st', knownTestReal := ktr', knownTestRand := kr' } := by
                  intro ktr' kr' dk hSubTr hSubKr hSyncI hSyncR
                  let dst' := { dst with stBase := st', knownTestReal := ktr', knownTestRand := kr' }
                  have hInitSame : ∀ s ∈ st'.sessions, ∃ s0 ∈ dst.stBase.sessions,
                      s0.sid = s.sid ∧ s0.pKeys = s.pKeys ∧ s0.fresh = s.fresh ∧ s0.revealed = s.revealed ∧
                      (s.tested = true → s0.tested = true ∨ s0 = e) := fun s hs => by
                    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
                    by_cases hEq : s0.sid == sid
                    · have hs0Eq : s0 = e := by
                        obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                        have hMapS : (dst.stBase.sessions.map (·.sid)).Nodup := by
                          simpa [assembleState, List.map_map, Function.comp_def, assembleInit] using hR0.initSidNodup
                        exact mem_unique_of_map_nodup hMapS hs0 heMem ((beq_iff_eq.mp hEq).trans heSid.symm)
                      exact ⟨s0, hs0, by simp [hEq], by simp [hEq], by simp [hEq], by simp [hEq], fun _ => Or.inr hs0Eq⟩
                    · exact ⟨s0, hs0, by simp [hEq], by simp [hEq], by simp [hEq], by simp [hEq], fun hT => Or.inl (by simpa [hEq] using hT)⟩
                  have hInSt' : ∀ s0 ∈ dst.stBase.sessions,
                      ∃ s ∈ st'.sessions, s.sid = s0.sid ∧ s.pKeys = s0.pKeys ∧ s.fresh = s0.fresh ∧
                        s.revealed = s0.revealed ∧ (s0.tested = true → s.tested = true) := fun s0 hs0 => by
                    by_cases hEq : s0.sid == sid
                    · exact ⟨{ s0 with tested := true }, List.mem_map.mpr ⟨s0, hs0, by simp [hEq]⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩
                    · exact ⟨s0, List.mem_map.mpr ⟨s0, hs0, by simp [hEq]⟩, rfl, rfl, rfl, rfl, id⟩
                  refine { hInv with
                    rich := hMkRich dst' hInv.prfTagsNd
                      (fun s hs t0 ht0 => let ⟨s0, hs0, hSid, _⟩ := hInitSame s hs; hInv.initTagsIn s0 hs0 t0 (hSid.symm ▸ ht0))
                      hInv.respTagsIn (by
                        obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
                        refine ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0, .drKeyResp (lookupKey rm0 e.pKeys), ?_⟩
                        simp only [activePrfRichStep, activeDispatch, assembleState, find?_map_assembleInit_sid,
                          hFI, Option.map_some, assembleInit, hCond, ↓reduceIte, StateT.run_pure,
                          mem_support_pure_iff, hMapEq]
                        rfl),
                    initTagsIn := fun s hs t0 ht0 =>
                      let ⟨s0, hs0, hSid, _⟩ := hInitSame s hs; hInv.initTagsIn s0 hs0 t0 (hSid.symm ▸ ht0),
                    randKeysMem := fun pk => by
                      rw [hInv.randKeysMem]
                      constructor
                      · rintro (⟨s0, hs0, hPK⟩ | hR)
                        · obtain ⟨s, hs, _, hPK', _⟩ := hInSt' s0 hs0; exact Or.inl ⟨s, hs, hPK'.trans hPK⟩
                        · exact Or.inr hR
                      · rintro (⟨s, hs, hPK⟩ | hR)
                        · obtain ⟨s0, hs0, _, hPK', _⟩ := hInitSame s hs; exact Or.inl ⟨s0, hs0, hPK'.trans hPK⟩
                        · exact Or.inr hR,
                    leakWf := fun p hp => by
                      obtain ⟨h1, h2⟩ := hInv.leakWf p hp
                      refine ⟨h1, ?_⟩
                      rcases h2 with ⟨s0, hs0, hT, hB⟩ | hR
                      · obtain ⟨s, hs, hSid, _, hFr, hRv, _⟩ := hInSt' s0 hs0
                        exact Or.inl ⟨s, hs, hSid.symm ▸ hT, hRv ▸ hFr ▸ hB⟩
                      · exact Or.inr hR,
                    testRealWf := fun p hp => by
                      rcases hSubTr p hp with hOld | rfl
                      · obtain ⟨h1, h2⟩ := hInv.testRealWf p hOld
                        refine ⟨h1, ?_⟩
                        rcases h2 with ⟨s0, hs0, hTe, hT⟩ | hR
                        · obtain ⟨s, hs, hSid, _, _, _, hTe'⟩ := hInSt' s0 hs0
                          exact Or.inl ⟨s, hs, hTe' hTe, hSid.symm ▸ hT⟩
                        · exact Or.inr hR
                      · exact ⟨htMem, Or.inl ⟨{ e with tested := true }, List.mem_map.mpr ⟨e, heMem, by simp [heSid]⟩, rfl, ht⟩⟩,
                    testRandWf := fun p hp => by
                      rcases hSubKr p hp with hOld | rfl
                      · rcases hInv.testRandWf p hOld with ⟨s0, hs0, hTe, hPK⟩ | hR
                        · obtain ⟨s, hs, _, hPK', _, _, hTe'⟩ := hInSt' s0 hs0
                          exact Or.inl ⟨s, hs, hTe' hTe, hPK'.trans hPK⟩
                        · exact Or.inr hR
                      · exact Or.inl ⟨{ e with tested := true }, List.mem_map.mpr ⟨e, heMem, by simp [heSid]⟩, rfl, rfl⟩,
                    testedSync := ⟨hSyncI, hSyncR⟩ }
                simp only [Bool.false_eq_true, ↓reduceIte, ht]
                cases hKR : dst.knownTestRand.find? fun p => p.1 == e.pKeys with
                | some pK =>
                    rcases pK with ⟨pkHit, dkHit⟩
                    have hpkEq : pkHit = e.pKeys := by simpa using List.find?_some hKR
                    subst hpkEq
                    -- Deduce `dst.knownTestReal.find? (·.1 == t) = some (t, dkHit)`!
                    have hKRealHit : dst.knownTestReal.find? (fun p => p.1 == t) = some (t, dkHit) := by
                      obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                      rcases hInv.testRandWf (e.pKeys, dkHit) (List.mem_of_find?_eq_some hKR) with
                        ⟨sT, hsT, hTeS, hPKS⟩ | ⟨rT, hrT, hTeR, hPKR⟩
                      · exfalso
                        have hEqS := init_pKeys_inj hP hR0 hNoDh2 (List.mem_map_of_mem hsT) (List.mem_map_of_mem heMem) hPKS
                        have hTF : sT.tested = e.tested := by simpa [assembleInit] using congrArg ActiveInitSess.tested hEqS
                        rw [hTeS, hCondT.2.1] at hTF; cases hTF
                      · have hTagR := forward_partner_tag_of_tag hP hR0 hNoPk (List.mem_map_of_mem heMem) (List.mem_map_of_mem hrT) hPKR.symm ht
                        obtain ⟨tR, dkR, hTR, hF1, hF2⟩ := hInv.testedSync.2 rT hrT hTeR
                        have htEq : tR = t := Option.some.inj (hTR.symm.trans hTagR)
                        subst htEq
                        rw [hPKR, hKR] at hF2; injection hF2 with hEqP; injection hEqP with _ hDkEq
                        subst hDkEq; exact hF1
                    have hInv' : DefInv P M_send { dst with stBase := st' } :=
                      hMkTestInv dst.knownTestReal dst.knownTestRand dkHit
                        (fun _ h => Or.inl h) (fun _ h => Or.inl h)
                        (fun s hs hTe => by
                          rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
                          by_cases hEq : s0.sid == sid
                          · obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                            have hMapS : (dst.stBase.sessions.map (·.sid)).Nodup := by
                              simpa [assembleState, List.map_map, Function.comp_def, assembleInit] using hR0.initSidNodup
                            have hs0Eq : s0 = e := mem_unique_of_map_nodup hMapS hs0 heMem ((beq_iff_eq.mp hEq).trans heSid.symm)
                            subst hs0Eq; simp [hEq, ht, hKRealHit, hKR]
                          · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hTe ⊢
                            exact hInv.testedSync.1 s0 hs0 hTe)
                        hInv.testedSync.2
                    simp only [pure_bind]
                    refine (evalDistEq_bind_right_of_mem_support _ fun pm hpm =>
                      evalDistEq_bind_right_of_mem_support _ fun rm hrm => ?_).trans
                      (evalDistEq_fill_nochange (fun _ => hInv') hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩)
                    cases secb with
                    | true =>
                        have hHit : (prfKnown true dst).find? (fun p => p.1 == t) = some (t, dkHit) := by
                          unfold prfKnown; simp only [↓reduceIte, find?_append_eq_of_left_none hNotLeak, hKRealHit]
                        have hLk := lookupKey_of_find?_some (fillList_find?_of_known hpm htMem hHit)
                        simp only [hLk]; rfl
                    | false =>
                        have hHit : (randKnown false dst).find? (fun p => p.1 == e.pKeys) = some (e.pKeys, dkHit) := hKR
                        have hLk := lookupKey_of_find?_some (fillList_find?_of_known hrm hPKMem hHit)
                        simp only [hLk]; rfl
                | none =>
                    -- Neither `knownTestRand[e.pKeys]` nor `knownTestReal[t]` is known!
                    have hKRealNone : dst.knownTestReal.find? (fun p => p.1 == t) = none := by
                      rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                      obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                      rcases (hInv.testRealWf p hp).2 with ⟨sT, hsT, hTeS, hTagS⟩ | ⟨rT, hrT, hTeR, hTagR⟩
                      · have hEqS := init_tag_inj hR0 hNoDh2 (List.mem_map_of_mem hsT) (List.mem_map_of_mem heMem) hTagS ht
                        have hTF : sT.tested = e.tested := by simpa [assembleInit] using congrArg ActiveInitSess.tested hEqS
                        rw [hTeS, hCondT.2.1] at hTF; cases hTF
                      · have hPart := backward_partner_tag hP hR0 hNoPk (List.mem_map_of_mem heMem) hEPqHon (List.mem_map_of_mem hrT) ht hTagR
                        have hPart' : e.pKeys = rT.pKeys := by simpa [assembleInit, assembleResp] using hPart
                        obtain ⟨_, dkR, _, _, hF2⟩ := hInv.testedSync.2 rT hrT hTeR
                        rw [← hPart', hKR] at hF2; cases hF2
                    have hInvOfDk : ∀ dk, DefInv P M_send
                        { dst with
                          stBase := st', knownTestReal := (t, dk) :: dst.knownTestReal,
                          knownTestRand := (e.pKeys, dk) :: dst.knownTestRand } := fun dk =>
                      hMkTestInv ((t, dk) :: dst.knownTestReal) ((e.pKeys, dk) :: dst.knownTestRand) dk
                        (fun p hp => (List.mem_cons.mp hp).symm) (fun p hp => (List.mem_cons.mp hp).symm)
                        (fun s hs hTe => by
                          rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
                          by_cases hEq : s0.sid == sid
                          · obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                            have hMapS : (dst.stBase.sessions.map (·.sid)).Nodup := by
                              simpa [assembleState, List.map_map, Function.comp_def, assembleInit] using hR0.initSidNodup
                            have hs0Eq : s0 = e := mem_unique_of_map_nodup hMapS hs0 heMem ((beq_iff_eq.mp hEq).trans heSid.symm)
                            subst hs0Eq; simp [hEq, ht]
                          · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hTe ⊢
                            obtain ⟨t0, dk0, hT0, hF1, hF2⟩ := hInv.testedSync.1 s0 hs0 hTe
                            have htNe : t ≠ t0 := fun h => by subst h; rw [hKRealNone] at hF1; cases hF1
                            have hpkNe : e.pKeys ≠ s0.pKeys := fun h => by rw [← h, hKR] at hF2; cases hF2
                            exact ⟨t0, dk0, hT0, by simp [beq_false_of_ne htNe, hF1], by simp [beq_false_of_ne hpkNe, hF2]⟩)
                        (fun r hr hTe => by
                          obtain ⟨t0, dk0, hT0, hF1, hF2⟩ := hInv.testedSync.2 r hr hTe
                          have htNe : t ≠ t0 := fun h => by subst h; rw [hKRealNone] at hF1; cases hF1
                          have hpkNe : e.pKeys ≠ r.pKeys := fun h => by rw [← h, hKR] at hF2; cases hF2
                          exact ⟨t0, dk0, hT0, by simp [beq_false_of_ne htNe, hF1], by simp [beq_false_of_ne hpkNe, hF2]⟩)
                    cases secb with
                    | true =>
                        simp only [↓reduceIte]
                        have hPrfNone : (prfKnown true dst).find? (fun p => p.1 == t) = none := by
                          unfold prfKnown; simp only [↓reduceIte, find?_append_eq_of_left_none hNotLeak, hKRealNone]
                        have hPull :
                            (fillList (prfKnown true dst) dst.prfTags >>= fun pm =>
                              fillList (randKnown true dst) dst.randKeys >>= fun rm =>
                                contRich (.drKeyResp (lookupKey pm t))
                                  (assembleState true pm rm { dst with stBase := st' }).1 dst.hmeta) =
                            ((fillList (prfKnown true dst) dst.prfTags >>= fun pm =>
                              pure (lookupKey pm t, pm)) >>= fun (dk, pm) =>
                              fillList (randKnown true dst) dst.randKeys >>= fun rm =>
                                contRich (.drKeyResp dk)
                                  (assembleState true pm rm { dst with stBase := st' }).1 dst.hmeta) := by
                          simp
                        simp only [assembleState] at hPull
                        rw [hPull]
                        refine ((fillList_update_known (prfKnown true dst) dst.prfTags
                          hInv.prfTagsNd t htMem hPrfNone).bind_left _).trans ?_
                        simp only [bind_assoc, pure_bind]
                        refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                        let dst' := { dst with
                          stBase := st', knownTestReal := (t, dk) :: dst.knownTestReal,
                          knownTestRand := (e.pKeys, dk) :: dst.knownTestRand }
                        have hCongr : fillList ((t, dk) :: prfKnown true dst) dst.prfTags =
                            fillList (prfKnown true dst') dst.prfTags := by
                          refine fillList_congr_known _ _ dst.prfTags fun x _ => ?_
                          unfold prfKnown; simp only [↓reduceIte, dst']
                          by_cases hx : t = x
                          · subst hx; simp [find?_append_eq_of_left_none hNotLeak]
                          · simp only [List.find?_cons, beq_false_of_ne hx]
                            cases hLx : dst.knownLeak.find? fun p => p.1 == x with
                            | some a => simp [find?_append_eq_of_left_some hLx]
                            | none => simp [find?_append_eq_of_left_none hLx, beq_false_of_ne hx]
                        rw [hCongr]
                        simpa only [fill, prfKnown, randKnown, dst', assembleState, ↓reduceIte, bind_assoc, pure_bind] using
                          hCont (.drKeyResp dk) dst' hD' (hInvOfDk dk)
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        have hSwap :
                            (fillList (prfKnown false dst) dst.prfTags >>= fun pm =>
                              fillList (randKnown false dst) dst.randKeys >>= fun rm =>
                                contRich (.drKeyResp (lookupKey rm e.pKeys))
                                  (assembleState false pm rm { dst with stBase := st' }).1 dst.hmeta) =ᵈ
                            ((fillList (randKnown false dst) dst.randKeys >>= fun rm =>
                              pure (lookupKey rm e.pKeys, rm)) >>= fun (dk, rm) =>
                              fillList (prfKnown false dst) dst.prfTags >>= fun pm =>
                                contRich (.drKeyResp dk)
                                  (assembleState false pm rm { dst with stBase := st' }).1 dst.hmeta) := by
                          refine (evalDistEq_bind_bind_swap _ _ _).trans ?_; simp
                        simp only [assembleState] at hSwap
                        refine hSwap.trans ?_
                        refine ((fillList_update_known (randKnown false dst) dst.randKeys
                          hInv.randKeysNd e.pKeys hPKMem hKR).bind_left _).trans ?_
                        simp only [bind_assoc, pure_bind]
                        refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                        let dst' := { dst with
                          stBase := st', knownTestReal := (t, dk) :: dst.knownTestReal,
                          knownTestRand := (e.pKeys, dk) :: dst.knownTestRand }
                        refine (evalDistEq_bind_bind_swap _ _ _).trans ?_
                        simpa only [fill, prfKnown, randKnown, dst', assembleState, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] using
                          hCont (.drKeyResp dk) dst' hD' (hInvOfDk dk)
          · simp only [eq_false hCond, ↓reduceIte, pure_bind]
            exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
      | none =>
          simp only [Option.map_none]
          cases hFR : dst.stBase.respSessions.find? fun r => r.sid == sid with
          | none =>
              simp only [Option.map_none, StateT.run_pure, pure_bind]
              exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
          | some r =>
              have hrMem := List.mem_of_find?_eq_some hFR
              have hrSid : r.sid = sid := by simpa using List.find?_some hFR
              simp only [Option.map_some, assembleResp, hRunIte, StateT.run_pure]
              by_cases hCond : (r.senderHon && !r.tested && !r.revealed) = true
              · simp only [hCond, ↓reduceIte, pure_bind]
                have hCondT : r.senderHon = true ∧ r.tested = false ∧ r.revealed = false := by
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
                  exact ⟨hCond.1.1, hCond.1.2, hCond.2⟩
                let st' := { dst.stBase with respSessions := dst.stBase.respSessions.map fun (x : ActiveRespSess S) =>
                  if x.sid == sid then { x with tested := true } else x }
                have hMapEq : ∀ pm rm,
                    (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).map
                      (fun x => if x.sid == sid then { x with tested := true } else x) =
                    st'.respSessions.map (assembleResp dst.hmeta pm rm) := fun pm rm => by
                  rw [List.map_map, List.map_map]; congr 1; funext x
                  simp only [Function.comp_def, assembleResp]; by_cases hS : x.sid == sid <;> simp [hS]
                simp only [hMapEq]
                cases hD' : isDeadRich st' dst.hmeta with
                | true =>
                    simp only [↓reduceIte, pure_bind]
                    rw [hDeadDef _ _ hD']
                    refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                      (evalDistEq_bind_right_of_mem_support _ fun rm _ => by
                        rw [hDeadRich _ _ _ (by
                          change isDeadRich (assembleState secb pm rm { dst with stBase := st' }).1
                            (assembleState secb pm rm { dst with stBase := st' }).2 = true
                          rw [isDeadRich_assembleState]; exact hD')]).trans
                        (evalDistEq_bind_const _ _)).trans (evalDistEq_bind_const _ _)
                | false =>
                    have hRTagSome : ∃ t, dst.hmeta.findRespTag r.sid = some t := by
                      unfold isDeadRich at hD'
                      simp only [Bool.or_eq_false_iff, List.any_eq_false] at hD'
                      have hrIn : { r with tested := true } ∈ st'.respSessions :=
                        List.mem_map.mpr ⟨r, hrMem, by simp [hrSid]⟩
                      have hK := Bool.eq_false_iff.mpr (hD'.2 _ hrIn)
                      simp only [Bool.true_and, Bool.or_eq_false_iff] at hK
                      cases hT : dst.hmeta.findRespTag r.sid with
                      | none => simp [hT] at hK
                      | some t => exact ⟨t, rfl⟩
                    rcases hRTagSome with ⟨t, ht⟩
                    have htMem : t ∈ dst.prfTags := hInv.respTagsIn r hrMem t ht
                    have hPKMem : r.pKeys ∈ dst.randKeys := (hInv.randKeysMem r.pKeys).mpr (Or.inr ⟨r, hrMem, rfl⟩)
                    have hNotLeak : dst.knownLeak.find? (fun p => p.1 == t) = none := by
                      rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                      obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                      rcases (hInv.leakWf p hp).2 with ⟨sL, hsL, hTagSL, hBadSL⟩ | ⟨rL, hrL, hTagRL, hBadRL⟩
                      · unfold isDeadRich at hD'; simp only [Bool.or_eq_false_iff, List.any_eq_false] at hD'
                        have hrIn : { r with tested := true } ∈ st'.respSessions :=
                          List.mem_map.mpr ⟨r, hrMem, by simp [hrSid]⟩
                        have hK := Bool.eq_false_iff.mpr (hD'.2 _ hrIn)
                        simp only [Bool.true_and, Bool.or_eq_false_iff, List.any_eq_false] at hK
                        have hK2 := Bool.eq_false_iff.mpr (hK.2 sL hsL)
                        simp only [hTagSL, ht, beq_self_eq_true, Bool.true_or, Bool.true_and,
                          Bool.or_eq_false_iff, Bool.not_eq_false'] at hK2
                        rcases hBadSL with h1 | h2
                        · simp [hK2] at h1
                        · simp [hK2] at h2
                      · have hEqR := resp_tag_inj hP hR0 (List.mem_map_of_mem hrL) (List.mem_map_of_mem hrMem) hTagRL ht
                        have hSH : rL.senderHon = r.senderHon := by simpa [assembleResp] using congrArg ActiveRespSess.senderHon hEqR
                        have hRv : rL.revealed = r.revealed := by simpa [assembleResp] using congrArg ActiveRespSess.revealed hEqR
                        rcases hBadRL with h1 | h2
                        · simp [hCondT.2.2, hRv] at h1
                        · simp [hCondT.1, hSH] at h2
                    have hRespSame : ∀ x ∈ st'.respSessions, ∃ x0 ∈ dst.stBase.respSessions,
                        x0.sid = x.sid ∧ x0.pKeys = x.pKeys ∧ x0.senderHon = x.senderHon ∧ x0.revealed = x.revealed ∧
                        (x.tested = true → x0.tested = true ∨ x0 = r) := fun x hx => by
                      rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
                      by_cases hEq : x0.sid == sid
                      · obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                        have hMapR : (dst.stBase.respSessions.map (·.sid)).Nodup := by
                          simpa [assembleState, List.map_map, Function.comp_def, assembleResp] using hR0.respSidNodup
                        have hx0Eq : x0 = r := mem_unique_of_map_nodup hMapR hx0 hrMem ((beq_iff_eq.mp hEq).trans hrSid.symm)
                        exact ⟨x0, hx0, by simp [hEq], by simp [hEq], by simp [hEq], by simp [hEq], fun _ => Or.inr hx0Eq⟩
                      · exact ⟨x0, hx0, by simp [hEq], by simp [hEq], by simp [hEq], by simp [hEq], fun hT => Or.inl (by simpa [hEq] using hT)⟩
                    have hInSt' : ∀ x0 ∈ dst.stBase.respSessions,
                        ∃ x ∈ st'.respSessions, x.sid = x0.sid ∧ x.pKeys = x0.pKeys ∧ x.senderHon = x0.senderHon ∧
                          x.revealed = x0.revealed ∧ (x0.tested = true → x.tested = true) := fun x0 hx0 => by
                      by_cases hEq : x0.sid == sid
                      · exact ⟨{ x0 with tested := true }, List.mem_map.mpr ⟨x0, hx0, by simp [hEq]⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩
                      · exact ⟨x0, List.mem_map.mpr ⟨x0, hx0, by simp [hEq]⟩, rfl, rfl, rfl, rfl, id⟩
                    have hMkRespBase : ∀ (ktr' : List (ActiveTag × DRKey)) (kr' : List (ActivePKeys × DRKey)) (dk : DRKey),
                        (∀ p ∈ ktr', p ∈ dst.knownTestReal ∨ p = (t, dk)) →
                        (∀ p ∈ kr', p ∈ dst.knownTestRand ∨ p = (r.pKeys, dk)) →
                        (∀ s ∈ dst.stBase.sessions, s.tested = true →
                          ∃ t0 dk0, dst.hmeta.findInitTag s.sid = some t0 ∧
                            ktr'.find? (fun p => p.1 == t0) = some (t0, dk0) ∧
                            kr'.find? (fun p => p.1 == s.pKeys) = some (s.pKeys, dk0)) →
                        (∀ x ∈ st'.respSessions, x.tested = true →
                          ∃ t0 dk0, dst.hmeta.findRespTag x.sid = some t0 ∧
                            ktr'.find? (fun p => p.1 == t0) = some (t0, dk0) ∧
                            kr'.find? (fun p => p.1 == x.pKeys) = some (x.pKeys, dk0)) →
                        DefInv P M_send { dst with stBase := st', knownTestReal := ktr', knownTestRand := kr' } := by
                      intro ktr' kr' dk hSubTr hSubKr hSyncI hSyncR
                      let dst' := { dst with stBase := st', knownTestReal := ktr', knownTestRand := kr' }
                      exact { hInv with
                        rich := hMkRich dst' hInv.prfTagsNd hInv.initTagsIn
                          (fun x hx t0 ht0 => let ⟨x0, hx0, hSid, _⟩ := hRespSame x hx; hInv.respTagsIn x0 hx0 t0 (hSid.symm ▸ ht0))
                          (by
                            obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
                            refine ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0, .drKeyResp (lookupKey rm0 r.pKeys), ?_⟩
                            simp only [activePrfRichStep, activeDispatch, assembleState,
                              find?_map_assembleInit_sid, find?_map_assembleResp_sid,
                              hFI, hFR, Option.map_none, Option.map_some, assembleResp,
                              hCond, ↓reduceIte, StateT.run_pure, mem_support_pure_iff, hMapEq]
                            rfl),
                        respTagsIn := fun x hx t0 ht0 =>
                          let ⟨x0, hx0, hSid, _⟩ := hRespSame x hx; hInv.respTagsIn x0 hx0 t0 (hSid.symm ▸ ht0),
                        randKeysMem := fun pk => by
                          rw [hInv.randKeysMem]
                          constructor
                          · rintro (hS | ⟨x0, hx0, hPK⟩)
                            · exact Or.inl hS
                            · obtain ⟨x, hx, _, hPK', _⟩ := hInSt' x0 hx0; exact Or.inr ⟨x, hx, hPK'.trans hPK⟩
                          · rintro (hS | ⟨x, hx, hPK⟩)
                            · exact Or.inl hS
                            · obtain ⟨x0, hx0, _, hPK', _⟩ := hRespSame x hx; exact Or.inr ⟨x0, hx0, hPK'.trans hPK⟩,
                        leakWf := fun p hp => by
                          obtain ⟨h1, h2⟩ := hInv.leakWf p hp
                          refine ⟨h1, ?_⟩
                          rcases h2 with hS | ⟨x0, hx0, hT, hB⟩
                          · exact Or.inl hS
                          · obtain ⟨x, hx, hSid, _, hSH, hRv, _⟩ := hInSt' x0 hx0
                            exact Or.inr ⟨x, hx, hSid.symm ▸ hT, hRv ▸ hSH ▸ hB⟩,
                        testRealWf := fun p hp => by
                          rcases hSubTr p hp with hOld | rfl
                          · obtain ⟨h1, h2⟩ := hInv.testRealWf p hOld
                            refine ⟨h1, ?_⟩
                            rcases h2 with hS | ⟨x0, hx0, hTe, hT⟩
                            · exact Or.inl hS
                            · obtain ⟨x, hx, hSid, _, _, _, hTe'⟩ := hInSt' x0 hx0
                              exact Or.inr ⟨x, hx, hTe' hTe, hSid.symm ▸ hT⟩
                          · exact ⟨htMem, Or.inr ⟨{ r with tested := true }, List.mem_map.mpr ⟨r, hrMem, by simp [hrSid]⟩, rfl, ht⟩⟩,
                        testRandWf := fun p hp => by
                          rcases hSubKr p hp with hOld | rfl
                          · rcases hInv.testRandWf p hOld with hS | ⟨x0, hx0, hTe, hPK⟩
                            · exact Or.inl hS
                            · obtain ⟨x, hx, _, hPK', _, _, hTe'⟩ := hInSt' x0 hx0
                              exact Or.inr ⟨x, hx, hTe' hTe, hPK'.trans hPK⟩
                          · exact Or.inr ⟨{ r with tested := true }, List.mem_map.mpr ⟨r, hrMem, by simp [hrSid]⟩, rfl, rfl⟩,
                        testedSync := ⟨hSyncI, hSyncR⟩ }
                    -- Helper: any tested initiator in `dst` has `pqspkHon = true` (since `hAlive = false`)
                    have hTestedInitPq : ∀ sT ∈ dst.stBase.sessions, sT.tested = true → sT.pqspkHon = true := by
                      intro sT hsT hTeS
                      unfold isDeadRich at hAlive; simp only [Bool.or_eq_false_iff, List.any_eq_false] at hAlive
                      have hK := Bool.eq_false_iff.mpr (hAlive.1.2 sT hsT)
                      simp only [hTeS, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hK
                      exact hK.1.1.1.2
                    simp only [Bool.false_eq_true, ↓reduceIte, ht]
                    cases hKR : dst.knownTestRand.find? fun p => p.1 == r.pKeys with
                    | some pK =>
                        rcases pK with ⟨pkHit, dkHit⟩
                        have hpkEq : pkHit = r.pKeys := by simpa using List.find?_some hKR
                        subst hpkEq
                        have hKRealHit : dst.knownTestReal.find? (fun p => p.1 == t) = some (t, dkHit) := by
                          obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                          rcases hInv.testRandWf (r.pKeys, dkHit) (List.mem_of_find?_eq_some hKR) with
                            ⟨sT, hsT, hTeS, hPKS⟩ | ⟨rT, hrT, hTeR, hPKR⟩
                          · obtain ⟨tS, dkS, hTS, hF1, hF2⟩ := hInv.testedSync.1 sT hsT hTeS
                            have hTagR := forward_partner_tag_of_tag hP hR0 hNoPk (List.mem_map_of_mem hsT) (List.mem_map_of_mem hrMem) hPKS hTS
                            have htEq : tS = t := Option.some.inj (hTagR.symm.trans ht)
                            subst htEq
                            rw [hPKS, hKR] at hF2; injection hF2 with hEqP; injection hEqP with _ hDkEq
                            subst hDkEq; exact hF1
                          · exfalso
                            have hEqR := resp_pKeys_inj hR0 hNoPk (List.mem_map_of_mem hrT) (List.mem_map_of_mem hrMem) hPKR
                            have hTF : rT.tested = r.tested := by simpa [assembleResp] using congrArg ActiveRespSess.tested hEqR
                            rw [hTeR, hCondT.2.1] at hTF; cases hTF
                        have hInv' : DefInv P M_send { dst with stBase := st' } :=
                          hMkRespBase dst.knownTestReal dst.knownTestRand dkHit
                            (fun _ h => Or.inl h) (fun _ h => Or.inl h) hInv.testedSync.1 (fun x hx hTe => by
                              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
                              by_cases hEq : x0.sid == sid
                              · obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                                have hMapR : (dst.stBase.respSessions.map (·.sid)).Nodup := by
                                  simpa [assembleState, List.map_map, Function.comp_def, assembleResp] using hR0.respSidNodup
                                have hx0Eq : x0 = r := mem_unique_of_map_nodup hMapR hx0 hrMem ((beq_iff_eq.mp hEq).trans hrSid.symm)
                                subst hx0Eq; simp [hEq, ht, hKRealHit, hKR]
                              · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hTe ⊢
                                exact hInv.testedSync.2 x0 hx0 hTe)
                        simp only [pure_bind]
                        refine (evalDistEq_bind_right_of_mem_support _ fun pm hpm =>
                          evalDistEq_bind_right_of_mem_support _ fun rm hrm => ?_).trans
                          (evalDistEq_fill_nochange (fun _ => hInv') hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩)
                        cases secb with
                        | true =>
                            have hHit : (prfKnown true dst).find? (fun p => p.1 == t) = some (t, dkHit) := by
                              unfold prfKnown; simp only [↓reduceIte, find?_append_eq_of_left_none hNotLeak, hKRealHit]
                            have hLk := lookupKey_of_find?_some (fillList_find?_of_known hpm htMem hHit)
                            simp only [hLk]; rfl
                        | false =>
                            have hLk := lookupKey_of_find?_some (fillList_find?_of_known hrm hPKMem hKR)
                            simp only [hLk]; rfl
                    | none =>
                        have hKRealNone : dst.knownTestReal.find? (fun p => p.1 == t) = none := by
                          rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                          obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                          rcases (hInv.testRealWf p hp).2 with ⟨sT, hsT, hTeS, hTagS⟩ | ⟨rT, hrT, hTeR, hTagR⟩
                          · have hPart := backward_partner_tag hP hR0 hNoPk (List.mem_map_of_mem hsT)
                              (hTestedInitPq sT hsT hTeS) (List.mem_map_of_mem hrMem) hTagS ht
                            have hPart' : sT.pKeys = r.pKeys := by simpa [assembleInit, assembleResp] using hPart
                            obtain ⟨_, _, _, _, hF2⟩ := hInv.testedSync.1 sT hsT hTeS
                            rw [hPart', hKR] at hF2; cases hF2
                          · have hEqR := resp_tag_inj hP hR0 (List.mem_map_of_mem hrT) (List.mem_map_of_mem hrMem) hTagR ht
                            have hTF : rT.tested = r.tested := by simpa [assembleResp] using congrArg ActiveRespSess.tested hEqR
                            rw [hTeR, hCondT.2.1] at hTF; cases hTF
                        have hInvOfDk : ∀ dk, DefInv P M_send
                            { dst with
                              stBase := st', knownTestReal := (t, dk) :: dst.knownTestReal,
                              knownTestRand := (r.pKeys, dk) :: dst.knownTestRand } := fun dk =>
                          hMkRespBase ((t, dk) :: dst.knownTestReal) ((r.pKeys, dk) :: dst.knownTestRand) dk
                            (fun p hp => (List.mem_cons.mp hp).symm) (fun p hp => (List.mem_cons.mp hp).symm)
                            (fun s hs hTe => by
                              obtain ⟨t0, dk0, hT0, hF1, hF2⟩ := hInv.testedSync.1 s hs hTe
                              have htNe : t ≠ t0 := fun h => by subst h; rw [hKRealNone] at hF1; cases hF1
                              have hpkNe : r.pKeys ≠ s.pKeys := fun h => by rw [← h, hKR] at hF2; cases hF2
                              exact ⟨t0, dk0, hT0, by simp [beq_false_of_ne htNe, hF1], by simp [beq_false_of_ne hpkNe, hF2]⟩)
                            (fun x hx hTe => by
                              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
                              by_cases hEq : x0.sid == sid
                              · obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                                have hMapR : (dst.stBase.respSessions.map (·.sid)).Nodup := by
                                  simpa [assembleState, List.map_map, Function.comp_def, assembleResp] using hR0.respSidNodup
                                have hx0Eq : x0 = r := mem_unique_of_map_nodup hMapR hx0 hrMem ((beq_iff_eq.mp hEq).trans hrSid.symm)
                                subst hx0Eq; simp [hEq, ht]
                              · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hTe ⊢
                                obtain ⟨t0, dk0, hT0, hF1, hF2⟩ := hInv.testedSync.2 x0 hx0 hTe
                                have htNe : t ≠ t0 := fun h => by subst h; rw [hKRealNone] at hF1; cases hF1
                                have hpkNe : r.pKeys ≠ x0.pKeys := fun h => by rw [← h, hKR] at hF2; cases hF2
                                exact ⟨t0, dk0, hT0, by simp [beq_false_of_ne htNe, hF1], by simp [beq_false_of_ne hpkNe, hF2]⟩)
                        cases secb with
                        | true =>
                            simp only [↓reduceIte]
                            have hPrfNone : (prfKnown true dst).find? (fun p => p.1 == t) = none := by
                              unfold prfKnown; simp only [↓reduceIte, find?_append_eq_of_left_none hNotLeak, hKRealNone]
                            have hPull :
                                (fillList (prfKnown true dst) dst.prfTags >>= fun pm =>
                                  fillList (randKnown true dst) dst.randKeys >>= fun rm =>
                                    contRich (.drKeyResp (lookupKey pm t))
                                      (assembleState true pm rm { dst with stBase := st' }).1 dst.hmeta) =
                                ((fillList (prfKnown true dst) dst.prfTags >>= fun pm =>
                                  pure (lookupKey pm t, pm)) >>= fun (dk, pm) =>
                                  fillList (randKnown true dst) dst.randKeys >>= fun rm =>
                                    contRich (.drKeyResp dk)
                                      (assembleState true pm rm { dst with stBase := st' }).1 dst.hmeta) := by
                              simp
                            simp only [assembleState] at hPull
                            rw [hPull]
                            refine ((fillList_update_known (prfKnown true dst) dst.prfTags
                              hInv.prfTagsNd t htMem hPrfNone).bind_left _).trans ?_
                            simp only [bind_assoc, pure_bind]
                            refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                            let dst' := { dst with
                              stBase := st', knownTestReal := (t, dk) :: dst.knownTestReal,
                              knownTestRand := (r.pKeys, dk) :: dst.knownTestRand }
                            have hCongr : fillList ((t, dk) :: prfKnown true dst) dst.prfTags =
                                fillList (prfKnown true dst') dst.prfTags := by
                              refine fillList_congr_known _ _ dst.prfTags fun x _ => ?_
                              unfold prfKnown; simp only [↓reduceIte, dst']
                              by_cases hx : t = x
                              · subst hx; simp [find?_append_eq_of_left_none hNotLeak]
                              · simp only [List.find?_cons, beq_false_of_ne hx]
                                cases hLx : dst.knownLeak.find? fun p => p.1 == x with
                                | some a => simp [find?_append_eq_of_left_some hLx]
                                | none => simp [find?_append_eq_of_left_none hLx, beq_false_of_ne hx]
                            rw [hCongr]
                            simpa only [fill, prfKnown, randKnown, dst', assembleState, ↓reduceIte, bind_assoc, pure_bind] using
                              hCont (.drKeyResp dk) dst' hD' (hInvOfDk dk)
                        | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            have hSwap :
                                (fillList (prfKnown false dst) dst.prfTags >>= fun pm =>
                                  fillList (randKnown false dst) dst.randKeys >>= fun rm =>
                                    contRich (.drKeyResp (lookupKey rm r.pKeys))
                                      (assembleState false pm rm { dst with stBase := st' }).1 dst.hmeta) =ᵈ
                                ((fillList (randKnown false dst) dst.randKeys >>= fun rm =>
                                  pure (lookupKey rm r.pKeys, rm)) >>= fun (dk, rm) =>
                                  fillList (prfKnown false dst) dst.prfTags >>= fun pm =>
                                    contRich (.drKeyResp dk)
                                      (assembleState false pm rm { dst with stBase := st' }).1 dst.hmeta) := by
                              refine (evalDistEq_bind_bind_swap _ _ _).trans ?_; simp
                            simp only [assembleState] at hSwap
                            refine hSwap.trans ?_
                            refine ((fillList_update_known (randKnown false dst) dst.randKeys
                              hInv.randKeysNd r.pKeys hPKMem hKR).bind_left _).trans ?_
                            simp only [bind_assoc, pure_bind]
                            refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                            let dst' := { dst with
                              stBase := st', knownTestReal := (t, dk) :: dst.knownTestReal,
                              knownTestRand := (r.pKeys, dk) :: dst.knownTestRand }
                            refine (evalDistEq_bind_bind_swap _ _ _).trans ?_
                            simpa only [fill, prfKnown, randKnown, dst', assembleState, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] using
                              hCont (.drKeyResp dk) dst' hD' (hInvOfDk dk)
              · simp only [eq_false hCond, ↓reduceIte, pure_bind]
                exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
  | roQuery sec =>
      simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState,
        bind_assoc, pure_bind]
      cases roMode <;> exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
  | revealDhSecrets =>
      simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState,
        bind_assoc, pure_bind]
      have hEkMap : ∀ pm rm, (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).map (fun s => s.ekASk) =
          dst.stBase.sessions.map (fun s => s.ekASk) := fun pm rm => by
        rw [List.map_map]; rfl
      simp only [hEkMap]
      cases allowRevealDh <;> exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
  | revealSessionKey sid =>
      simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState,
        bind_assoc, pure_bind, find?_map_assembleInit_sid, find?_map_assembleResp_sid]
      cases hFI : dst.stBase.sessions.find? fun s => s.sid == sid with
      | some e =>
          have heMem := List.mem_of_find?_eq_some hFI
          have heSid : e.sid = sid := by simpa using List.find?_some hFI
          simp only [Option.map_some, assembleInit, hRunIte, StateT.run_pure]
          cases hET : e.tested with
          | true =>
              simp only [↓reduceIte, pure_bind]
              exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
              let st' := { dst.stBase with sessions := dst.stBase.sessions.map fun (s : ActiveInitSess S) =>
                if s.sid == sid then { s with revealed := true } else s }
              have hMapEq : ∀ pm rm,
                  (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).map
                    (fun s => if s.sid == sid then { s with revealed := true } else s) =
                  st'.sessions.map (assembleInit dst.hmeta pm rm) := fun pm rm => by
                rw [List.map_map, List.map_map]; congr 1; funext s
                simp only [Function.comp_def, assembleInit]; by_cases hS : s.sid == sid <;> simp [hS]
              simp only [hMapEq]
              cases hD' : isDeadRich st' dst.hmeta with
              | true =>
                  simp only [↓reduceIte, pure_bind]
                  rw [hDeadDef _ _ hD']
                  refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                    (evalDistEq_bind_right_of_mem_support _ fun rm _ => by
                      rw [hDeadRich _ _ _ (by
                        change isDeadRich (assembleState secb pm rm { dst with stBase := st' }).1
                          (assembleState secb pm rm { dst with stBase := st' }).2 = true
                        rw [isDeadRich_assembleState]; exact hD')]).trans
                      (evalDistEq_bind_const _ _)).trans (evalDistEq_bind_const _ _)
              | false =>
                  have hMkRevInv : ∀ (kl' : List (ActiveTag × DRKey)),
                      (∀ p ∈ kl', p ∈ dst.knownLeak ∨ dst.hmeta.findInitTag e.sid = some p.1) →
                      DefInv P M_send { dst with stBase := st', knownLeak := kl' } := fun kl' hSubL => by
                    let dst' := { dst with stBase := st', knownLeak := kl' }
                    have hSame : ∀ s ∈ st'.sessions, ∃ s0 ∈ dst.stBase.sessions,
                        s0.sid = s.sid ∧ s0.pKeys = s.pKeys ∧ s0.tested = s.tested ∧ s0.fresh = s.fresh := fun s hs => by
                      rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
                      by_cases hEq : s0.sid == sid <;> exact ⟨s0, hs0, by simp [hEq], by simp [hEq], by simp [hEq], by simp [hEq]⟩
                    have hInSt' : ∀ s0 ∈ dst.stBase.sessions, ∃ s ∈ st'.sessions,
                        s.sid = s0.sid ∧ s.pKeys = s0.pKeys ∧ s.tested = s0.tested ∧ s.fresh = s0.fresh ∧
                        (s0.revealed = true → s.revealed = true) := fun s0 hs0 => by
                      by_cases hEq : s0.sid == sid
                      · exact ⟨{ s0 with revealed := true }, List.mem_map.mpr ⟨s0, hs0, by simp [hEq]⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩
                      · exact ⟨s0, List.mem_map.mpr ⟨s0, hs0, by simp [hEq]⟩, rfl, rfl, rfl, rfl, id⟩
                    exact { hInv with
                      rich := hMkRich dst' hInv.prfTagsNd
                        (fun s hs t0 ht0 => let ⟨s0, hs0, hSid, _⟩ := hSame s hs; hInv.initTagsIn s0 hs0 t0 (hSid.symm ▸ ht0))
                        hInv.respTagsIn (by
                          obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
                          refine ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0,
                            .drKeyResp (match dst.hmeta.findInitTag e.sid with | some t => lookupKey pm0 t | none => e.drKeyReal), ?_⟩
                          simp only [activePrfRichStep, activeDispatch, assembleState, find?_map_assembleInit_sid,
                            hFI, Option.map_some, assembleInit, hET, Bool.false_eq_true, ↓reduceIte,
                            StateT.run_pure, mem_support_pure_iff, hMapEq]
                          rfl),
                      initTagsIn := fun s hs t0 ht0 => let ⟨s0, hs0, hSid, _⟩ := hSame s hs; hInv.initTagsIn s0 hs0 t0 (hSid.symm ▸ ht0),
                      randKeysMem := fun pk => by
                        rw [hInv.randKeysMem]; constructor
                        · rintro (⟨s0, hs0, hPK⟩ | hR)
                          · obtain ⟨s, hs, _, hPK', _⟩ := hInSt' s0 hs0; exact Or.inl ⟨s, hs, hPK'.trans hPK⟩
                          · exact Or.inr hR
                        · rintro (⟨s, hs, hPK⟩ | hR)
                          · obtain ⟨s0, hs0, _, hPK', _⟩ := hSame s hs; exact Or.inl ⟨s0, hs0, hPK'.trans hPK⟩
                          · exact Or.inr hR,
                      leakWf := fun p hp => by
                        rcases hSubL p hp with hOld | hTagE
                        · obtain ⟨h1, h2⟩ := hInv.leakWf p hOld
                          refine ⟨h1, ?_⟩
                          rcases h2 with ⟨s0, hs0, hT, hB⟩ | hR
                          · obtain ⟨s, hs, hSid, _, _, hFr, hRv⟩ := hInSt' s0 hs0
                            exact Or.inl ⟨s, hs, hSid.symm ▸ hT, hB.elim (Or.inl ∘ hRv) (fun h => Or.inr (hFr.symm ▸ h))⟩
                          · exact Or.inr hR
                        · exact ⟨hInv.initTagsIn e heMem p.1 hTagE,
                            Or.inl ⟨{ e with revealed := true }, List.mem_map.mpr ⟨e, heMem, by simp [heSid]⟩, hTagE, Or.inl rfl⟩⟩,
                      testRealWf := fun p hp => by
                        obtain ⟨h1, h2⟩ := hInv.testRealWf p hp
                        refine ⟨h1, ?_⟩
                        rcases h2 with ⟨s0, hs0, hTe, hT⟩ | hR
                        · obtain ⟨s, hs, hSid, _, hTe', _⟩ := hInSt' s0 hs0
                          exact Or.inl ⟨s, hs, hTe'.trans hTe, hSid.symm ▸ hT⟩
                        · exact Or.inr hR,
                      testRandWf := fun p hp => by
                        rcases hInv.testRandWf p hp with ⟨s0, hs0, hTe, hPK⟩ | hR
                        · obtain ⟨s, hs, _, hPK', hTe', _⟩ := hInSt' s0 hs0
                          exact Or.inl ⟨s, hs, hTe'.trans hTe, hPK'.trans hPK⟩
                        · exact Or.inr hR,
                      testedSync := ⟨fun s hs hTe => by
                        obtain ⟨s0, hs0, hSid, hPK, hTe', _⟩ := hSame s hs
                        obtain ⟨t0, dk0, hT0, h1, h2⟩ := hInv.testedSync.1 s0 hs0 (hTe'.trans hTe)
                        exact ⟨t0, dk0, hSid.symm ▸ hT0, h1, hPK ▸ h2⟩, hInv.testedSync.2⟩ }
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hTag : dst.hmeta.findInitTag e.sid with
                  | none =>
                      dsimp only
                      simp only [pure_bind]
                      exact evalDistEq_fill_nochange (fun _ => hMkRevInv dst.knownLeak (fun _ h => Or.inl h))
                        hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
                  | some t =>
                      dsimp only
                      have htMem : t ∈ dst.prfTags := hInv.initTagsIn e heMem t hTag
                      cases hKL : dst.knownLeak.find? fun p => p.1 == t with
                      | some pL =>
                          rcases pL with ⟨tL, dkL⟩
                          have htLEq : tL = t := by simpa using List.find?_some hKL
                          subst tL
                          have hHit : (prfKnown secb dst).find? (fun p => p.1 == t) = some (t, dkL) := by
                            unfold prfKnown; cases secb
                            · exact hKL
                            · exact find?_append_eq_of_left_some hKL
                          simp only [pure_bind]
                          refine (evalDistEq_bind_right_of_mem_support _ fun pm hpm =>
                            evalDistEq_bind_right_of_mem_support _ fun rm _ => ?_).trans
                            (evalDistEq_fill_nochange (fun _ => hMkRevInv dst.knownLeak (fun _ h => Or.inl h))
                              hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩)
                          have hLk := lookupKey_of_find?_some (fillList_find?_of_known hpm htMem hHit)
                          simp only [hLk]; rfl
                      | none =>
                          have hNotTR : dst.knownTestReal.find? (fun p => p.1 == t) = none := by
                            rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                            obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                            rcases (hInv.testRealWf p hp).2 with ⟨sT, hsT, hTeS, hTagS⟩ | ⟨rT, hrT, hTeR, hTagR⟩
                            · have hEqS := init_tag_inj hR0 hNoDh2 (List.mem_map_of_mem hsT) (List.mem_map_of_mem heMem) hTagS hTag
                              have hTF : sT.tested = e.tested := by simpa [assembleInit] using congrArg ActiveInitSess.tested hEqS
                              rw [hTeS, hET] at hTF; cases hTF
                            · unfold isDeadRich at hD'; simp only [Bool.or_eq_false_iff, List.any_eq_false] at hD'
                              have hK := Bool.eq_false_iff.mpr (hD'.2 rT hrT)
                              simp only [hTeR, Bool.true_and, Bool.or_eq_false_iff, List.any_eq_false] at hK
                              have heIn : { e with revealed := true } ∈ st'.sessions :=
                                List.mem_map.mpr ⟨e, heMem, by simp [heSid]⟩
                              have hK2 := Bool.eq_false_iff.mpr (hK.2 _ heIn)
                              simp [hTag, hTagR] at hK2
                          have hPrfNone : (prfKnown secb dst).find? (fun p => p.1 == t) = none := by
                            unfold prfKnown; cases secb
                            · simp only [Bool.false_eq_true, ↓reduceIte, hKL]
                            · simp only [↓reduceIte, find?_append_eq_of_left_none hKL, hNotTR]
                          have hPull :
                              (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                  contRich (.drKeyResp (lookupKey pm t))
                                    (assembleState secb pm rm { dst with stBase := st' }).1 dst.hmeta) =
                              ((fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                pure (lookupKey pm t, pm)) >>= fun (dk, pm) =>
                                fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                  contRich (.drKeyResp dk)
                                    (assembleState secb pm rm { dst with stBase := st' }).1 dst.hmeta) := by
                            simp
                          simp only [assembleState] at hPull
                          rw [hPull]
                          refine ((fillList_update_known (prfKnown secb dst) dst.prfTags
                            hInv.prfTagsNd t htMem hPrfNone).bind_left _).trans ?_
                          simp only [bind_assoc, pure_bind]
                          refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                          let dst' := { dst with stBase := st', knownLeak := (t, dk) :: dst.knownLeak }
                          have hConsK : (t, dk) :: prfKnown secb dst = prfKnown secb dst' := by
                            unfold prfKnown; cases secb <;> rfl
                          have hRKEq : randKnown secb dst = randKnown secb dst' := by
                            unfold randKnown; cases secb <;> rfl
                          rw [hConsK, hRKEq]
                          simpa only [fill, dst', assembleState, bind_assoc, pure_bind] using
                            hCont (.drKeyResp dk) dst' hD'
                              (hMkRevInv ((t, dk) :: dst.knownLeak) fun p hp => by
                                rcases List.mem_cons.mp hp with rfl | hOld
                                · exact Or.inr hTag
                                · exact Or.inl hOld)
      | none =>
          simp only [Option.map_none]
          cases hFR : dst.stBase.respSessions.find? fun r => r.sid == sid with
          | none =>
              simp only [Option.map_none, StateT.run_pure, pure_bind]
              exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
          | some r =>
              have hrMem := List.mem_of_find?_eq_some hFR
              have hrSid : r.sid = sid := by simpa using List.find?_some hFR
              simp only [Option.map_some, assembleResp, hRunIte, StateT.run_pure]
              cases hRT : r.tested with
              | true =>
                  simp only [↓reduceIte, pure_bind]
                  exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
                  let st' := { dst.stBase with respSessions := dst.stBase.respSessions.map fun (x : ActiveRespSess S) =>
                    if x.sid == sid then { x with revealed := true } else x }
                  have hMapEq : ∀ pm rm,
                      (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).map
                        (fun x => if x.sid == sid then { x with revealed := true } else x) =
                      st'.respSessions.map (assembleResp dst.hmeta pm rm) := fun pm rm => by
                    rw [List.map_map, List.map_map]; congr 1; funext x
                    simp only [Function.comp_def, assembleResp]; by_cases hS : x.sid == sid <;> simp [hS]
                  simp only [hMapEq]
                  cases hD' : isDeadRich st' dst.hmeta with
                  | true =>
                      simp only [↓reduceIte, pure_bind]
                      rw [hDeadDef _ _ hD']
                      refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                        (evalDistEq_bind_right_of_mem_support _ fun rm _ => by
                          rw [hDeadRich _ _ _ (by
                            change isDeadRich (assembleState secb pm rm { dst with stBase := st' }).1
                              (assembleState secb pm rm { dst with stBase := st' }).2 = true
                            rw [isDeadRich_assembleState]; exact hD')]).trans
                          (evalDistEq_bind_const _ _)).trans (evalDistEq_bind_const _ _)
                  | false =>
                      have hMkRevInv : ∀ (kl' : List (ActiveTag × DRKey)),
                          (∀ p ∈ kl', p ∈ dst.knownLeak ∨ dst.hmeta.findRespTag r.sid = some p.1) →
                          DefInv P M_send { dst with stBase := st', knownLeak := kl' } := fun kl' hSubL => by
                        let dst' := { dst with stBase := st', knownLeak := kl' }
                        have hSame : ∀ x ∈ st'.respSessions, ∃ x0 ∈ dst.stBase.respSessions,
                            x0.sid = x.sid ∧ x0.pKeys = x.pKeys ∧ x0.tested = x.tested ∧ x0.senderHon = x.senderHon := fun x hx => by
                          rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
                          by_cases hEq : x0.sid == sid <;> exact ⟨x0, hx0, by simp [hEq], by simp [hEq], by simp [hEq], by simp [hEq]⟩
                        have hInSt' : ∀ x0 ∈ dst.stBase.respSessions, ∃ x ∈ st'.respSessions,
                            x.sid = x0.sid ∧ x.pKeys = x0.pKeys ∧ x.tested = x0.tested ∧ x.senderHon = x0.senderHon ∧
                            (x0.revealed = true → x.revealed = true) := fun x0 hx0 => by
                          by_cases hEq : x0.sid == sid
                          · exact ⟨{ x0 with revealed := true }, List.mem_map.mpr ⟨x0, hx0, by simp [hEq]⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩
                          · exact ⟨x0, List.mem_map.mpr ⟨x0, hx0, by simp [hEq]⟩, rfl, rfl, rfl, rfl, id⟩
                        exact { hInv with
                          rich := hMkRich dst' hInv.prfTagsNd hInv.initTagsIn
                            (fun x hx t0 ht0 => let ⟨x0, hx0, hSid, _⟩ := hSame x hx; hInv.respTagsIn x0 hx0 t0 (hSid.symm ▸ ht0))
                            (by
                              obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
                              refine ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0,
                                .drKeyResp (match dst.hmeta.findRespTag r.sid with | some t => lookupKey pm0 t | none => r.drKeyReal), ?_⟩
                              simp only [activePrfRichStep, activeDispatch, assembleState,
                                find?_map_assembleInit_sid, find?_map_assembleResp_sid,
                                hFI, hFR, Option.map_none, Option.map_some, assembleResp,
                                hRT, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, mem_support_pure_iff, hMapEq]
                              rfl),
                          respTagsIn := fun x hx t0 ht0 => let ⟨x0, hx0, hSid, _⟩ := hSame x hx; hInv.respTagsIn x0 hx0 t0 (hSid.symm ▸ ht0),
                          randKeysMem := fun pk => by
                            rw [hInv.randKeysMem]; constructor
                            · rintro (hS | ⟨x0, hx0, hPK⟩)
                              · exact Or.inl hS
                              · obtain ⟨x, hx, _, hPK', _⟩ := hInSt' x0 hx0; exact Or.inr ⟨x, hx, hPK'.trans hPK⟩
                            · rintro (hS | ⟨x, hx, hPK⟩)
                              · exact Or.inl hS
                              · obtain ⟨x0, hx0, _, hPK', _⟩ := hSame x hx; exact Or.inr ⟨x0, hx0, hPK'.trans hPK⟩,
                          leakWf := fun p hp => by
                            rcases hSubL p hp with hOld | hTagR
                            · obtain ⟨h1, h2⟩ := hInv.leakWf p hOld
                              refine ⟨h1, ?_⟩
                              rcases h2 with hS | ⟨x0, hx0, hT, hB⟩
                              · exact Or.inl hS
                              · obtain ⟨x, hx, hSid, _, _, hSH, hRv⟩ := hInSt' x0 hx0
                                exact Or.inr ⟨x, hx, hSid.symm ▸ hT, hB.elim (Or.inl ∘ hRv) (fun h => Or.inr (hSH.symm ▸ h))⟩
                            · exact ⟨hInv.respTagsIn r hrMem p.1 hTagR,
                                Or.inr ⟨{ r with revealed := true }, List.mem_map.mpr ⟨r, hrMem, by simp [hrSid]⟩, hTagR, Or.inl rfl⟩⟩,
                          testRealWf := fun p hp => by
                            obtain ⟨h1, h2⟩ := hInv.testRealWf p hp
                            refine ⟨h1, ?_⟩
                            rcases h2 with hS | ⟨x0, hx0, hTe, hT⟩
                            · exact Or.inl hS
                            · obtain ⟨x, hx, hSid, _, hTe', _⟩ := hInSt' x0 hx0
                              exact Or.inr ⟨x, hx, hTe'.trans hTe, hSid.symm ▸ hT⟩,
                          testRandWf := fun p hp => by
                            rcases hInv.testRandWf p hp with hS | ⟨x0, hx0, hTe, hPK⟩
                            · exact Or.inl hS
                            · obtain ⟨x, hx, _, hPK', hTe', _⟩ := hInSt' x0 hx0
                              exact Or.inr ⟨x, hx, hTe'.trans hTe, hPK'.trans hPK⟩,
                          testedSync := ⟨hInv.testedSync.1, fun x hx hTe => by
                            obtain ⟨x0, hx0, hSid, hPK, hTe', _⟩ := hSame x hx
                            obtain ⟨t0, dk0, hT0, h1, h2⟩ := hInv.testedSync.2 x0 hx0 (hTe'.trans hTe)
                            exact ⟨t0, dk0, hSid.symm ▸ hT0, h1, hPK ▸ h2⟩⟩ }
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      cases hTag : dst.hmeta.findRespTag r.sid with
                      | none =>
                          dsimp only
                          simp only [pure_bind]
                          exact evalDistEq_fill_nochange (fun _ => hMkRevInv dst.knownLeak (fun _ h => Or.inl h))
                            hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
                      | some t =>
                          dsimp only
                          have htMem : t ∈ dst.prfTags := hInv.respTagsIn r hrMem t hTag
                          cases hKL : dst.knownLeak.find? fun p => p.1 == t with
                          | some pL =>
                              rcases pL with ⟨tL, dkL⟩
                              have htLEq : tL = t := by simpa using List.find?_some hKL
                              subst tL
                              have hHit : (prfKnown secb dst).find? (fun p => p.1 == t) = some (t, dkL) := by
                                unfold prfKnown; cases secb
                                · exact hKL
                                · exact find?_append_eq_of_left_some hKL
                              simp only [pure_bind]
                              refine (evalDistEq_bind_right_of_mem_support _ fun pm hpm =>
                                evalDistEq_bind_right_of_mem_support _ fun rm _ => ?_).trans
                                (evalDistEq_fill_nochange (fun _ => hMkRevInv dst.knownLeak (fun _ h => Or.inl h))
                                  hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩)
                              have hLk := lookupKey_of_find?_some (fillList_find?_of_known hpm htMem hHit)
                              simp only [hLk]; rfl
                          | none =>
                              have hNotTR : dst.knownTestReal.find? (fun p => p.1 == t) = none := by
                                rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                                obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                                rcases (hInv.testRealWf p hp).2 with ⟨sT, hsT, hTeS, hTagS⟩ | ⟨rT, hrT, hTeR, hTagR⟩
                                · unfold isDeadRich at hD'; simp only [Bool.or_eq_false_iff, List.any_eq_false] at hD'
                                  have hK := Bool.eq_false_iff.mpr (hD'.1.2 sT hsT)
                                  simp only [hTeS, Bool.true_and, Bool.or_eq_false_iff, List.any_eq_false] at hK
                                  have hrIn : { r with revealed := true } ∈ st'.respSessions :=
                                    List.mem_map.mpr ⟨r, hrMem, by simp [hrSid]⟩
                                  have hK2 := Bool.eq_false_iff.mpr (hK.2 _ hrIn)
                                  simp [hTag, hTagS] at hK2
                                · have hEqR := resp_tag_inj hP hR0 (List.mem_map_of_mem hrT) (List.mem_map_of_mem hrMem) hTagR hTag
                                  have hTF : rT.tested = r.tested := by simpa [assembleResp] using congrArg ActiveRespSess.tested hEqR
                                  rw [hTeR, hRT] at hTF; cases hTF
                              have hPrfNone : (prfKnown secb dst).find? (fun p => p.1 == t) = none := by
                                unfold prfKnown; cases secb
                                · simp only [Bool.false_eq_true, ↓reduceIte, hKL]
                                · simp only [↓reduceIte, find?_append_eq_of_left_none hKL, hNotTR]
                              have hPull :
                                  (fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                    fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                      contRich (.drKeyResp (lookupKey pm t))
                                        (assembleState secb pm rm { dst with stBase := st' }).1 dst.hmeta) =
                                  ((fillList (prfKnown secb dst) dst.prfTags >>= fun pm =>
                                    pure (lookupKey pm t, pm)) >>= fun (dk, pm) =>
                                    fillList (randKnown secb dst) dst.randKeys >>= fun rm =>
                                      contRich (.drKeyResp dk)
                                        (assembleState secb pm rm { dst with stBase := st' }).1 dst.hmeta) := by
                                simp
                              simp only [assembleState] at hPull
                              rw [hPull]
                              refine ((fillList_update_known (prfKnown secb dst) dst.prfTags
                                hInv.prfTagsNd t htMem hPrfNone).bind_left _).trans ?_
                              simp only [bind_assoc, pure_bind]
                              refine evalDistEq_bind_right_of_mem_support sampleDRKey96 fun dk _ => ?_
                              let dst' := { dst with stBase := st', knownLeak := (t, dk) :: dst.knownLeak }
                              have hConsK : (t, dk) :: prfKnown secb dst = prfKnown secb dst' := by
                                unfold prfKnown; cases secb <;> rfl
                              have hRKEq : randKnown secb dst = randKnown secb dst' := by
                                unfold randKnown; cases secb <;> rfl
                              rw [hConsK, hRKEq]
                              simpa only [fill, dst', assembleState, bind_assoc, pure_bind] using
                                hCont (.drKeyResp dk) dst' hD'
                                  (hMkRevInv ((t, dk) :: dst.knownLeak) fun p hp => by
                                    rcases List.mem_cons.mp hp with rfl | hOld
                                    · exact Or.inr hTag
                                    · exact Or.inl hOld)
  | registerKey sk =>
      simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState, hRunIte,
        StateT.run_pure, bind_assoc, pure_bind]
      split_ifs with hLen
      · simp only [pure_bind]
        let dst' := { dst with stBase := { dst.stBase with advKeysP8 := P.pow8 (P.x25519Base sk) :: dst.stBase.advKeysP8 } }
        have hInv' : DefInv P M_send dst' := { hInv with
          rich := hMkRich dst' hInv.prfTagsNd hInv.initTagsIn hInv.respTagsIn (by
            obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
            refine ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0, .pkResp (P.x25519Base sk), ?_⟩
            simp [dst', activePrfRichStep, activeDispatch, assembleState, hLen]) }
        exact evalDistEq_fill_nochange (fun _ => hInv') hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
      · simp only [pure_bind]
        exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
  | revealSpkSk u j =>
      simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState,
        bind_assoc, pure_bind]
      cases hFB : dst.stBase.spkBundles.find? fun p => p.1 == (u.val, j.val) with
      | none =>
          simp only [StateT.run_pure, pure_bind]
          exact evalDistEq_fill_nochange (fun _ => hInv) hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩
      | some hit =>
          rcases hit with ⟨hKey, hEntry⟩
          simp only [StateT.run_pure, pure_bind]
          let dst' := { dst with stBase := { dst.stBase with
            spkBundles := dst.stBase.spkBundles.map fun (p : (Nat × Nat) × ActiveSpk) =>
              if p.1 == (u.val, j.val) then (p.1, { p.2 with revealed := true }) else p } }
          have hInv' : DefInv P M_send dst' := { hInv with
            rich := hMkRich dst' hInv.prfTagsNd hInv.initTagsIn hInv.respTagsIn (by
              obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := hInv.baseRich
              refine ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0, .spkSkResp hEntry.spkSk, ?_⟩
              simp only [dst', activePrfRichStep, activeDispatch, assembleState, hFB,
                StateT.run_pure, mem_support_pure_iff]) }
          exact evalDistEq_fill_nochange (fun _ => hInv') hCont hDeadRich hDeadDef ⟨rfl, rfl, rfl, rfl⟩

/-- Full multi-step induction: `fill secb dst >>= simAbortRich` is `secb`-independent and equals
`simAbortDef oa dst`. -/
theorem evalDistEq_simAbortRich_eq_simAbortDef {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (secb : Bool) (dst : ActiveDefState S)
    (hInv : DefInv P M_send dst) (hAlive : isDeadRich dst.stBase dst.hmeta = false) :
    (fill secb dst >>= fun (st, m) =>
      simAbortRich P M_send roMode allowRevealDh hybridCheck oa st m) =ᵈ
      simAbortDef P M_send roMode allowRevealDh hybridCheck oa dst := by
  induction oa using OracleComp.inductionOn generalizing dst with
  | pure b' =>
      unfold fill
      simp only [bind_assoc, pure_bind]
      refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
        (evalDistEq_bind_right_of_mem_support _ fun rm _ => by
          change (if isDeadRich (assembleState secb pm rm dst).1 (assembleState secb pm rm dst).2 ||
              !activeAllTestedClean hybridCheck (assembleState secb pm rm dst).1 then pure none
            else pure (some b')) =ᵈ
            (if isDeadRich dst.stBase dst.hmeta || !activeAllTestedClean hybridCheck dst.stBase then pure none
             else pure (some b'))
          rw [isDeadRich_assembleState, activeAllTestedClean_assembleState]).trans
          (evalDistEq_bind_const _ _)).trans (evalDistEq_bind_const _ _)
  | query_bind q k ih =>
      cases q with
      | inl u =>
          unfold simAbortRich simAbortDef
          refine (evalDistEq_bind_bind_swap (fill secb dst) _ _).trans ?_
          exact evalDistEq_bind_right_of_mem_support _ fun v _ => ih v dst hInv hAlive
      | inr kq =>
          unfold simAbortRich simAbortDef
          exact fill_step_commute hP roMode allowRevealDh kq secb dst hInv hAlive
            (fun r st' m' => if isDeadRich st' m' then pure none else simAbortRich P M_send roMode allowRevealDh hybridCheck (k r) st' m')
            (fun r dst' => if isDeadRich dst'.stBase dst'.hmeta then pure none else simAbortDef P M_send roMode allowRevealDh hybridCheck (k r) dst')
            (fun r dst' hA' hI' => by
              simp only [hA', Bool.false_eq_true, ↓reduceIte]
              have hEqA : (fill secb dst' >>= fun (st', m') =>
                  if isDeadRich st' m' then pure none else simAbortRich P M_send roMode allowRevealDh hybridCheck (k r) st' m') =
                  (fill secb dst' >>= fun (st', m') => simAbortRich P M_send roMode allowRevealDh hybridCheck (k r) st' m') := by
                unfold fill; simp only [bind_assoc, pure_bind]
                refine bind_congr fun pm => bind_congr fun rm => ?_
                rw [isDeadRich_assembleState, hA']; rfl
              rw [hEqA]; exact ih r dst' hI' hA')
            (fun r st' m' hD => by simp [hD])
            (fun r dst' hD => by simp [hD])

/-! ## §3. Hop 4 Zero-Bias on Good Runs & Final `F_M` Advantage Bound -/

/-- When `badPk || badDh2` aborts to a uniform coin, `activePrfRichRun` has exact `boolBias = 0`. -/
theorem active_hop4_noBad_boolBias_eq_zero {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (A : KeyIndAdversary S) :
    𝒟[activePrfRichRun P b roMode allowRevealDh A >>= fun (secb, b', finalSt, finalMeta) =>
      if finalMeta.badPk || finalMeta.badDh2 then $ᵗ Bool
      else if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool].boolBias = 0 := by
  have hOutIndep : ∀ secb : Bool,
      richOutcome P b roMode allowRevealDh hybridCheck A secb =ᵈ
        simAbortDef P (activeMSend S b) roMode allowRevealDh hybridCheck A.run (ActiveDefState.empty S) := by
    intro secb
    refine (evalDistEq_richOutcome_eq_simAbortRich hP roMode allowRevealDh hybridCheck A secb).trans ?_
    have hFill0 : fill secb (ActiveDefState.empty S) = pure (ActiveCoreState.empty S secb, Hop4Meta.empty S) := by
      simp [fill, ActiveDefState.empty, fillList, assembleState, ActiveCoreState.empty]
    have hSim := evalDistEq_simAbortRich_eq_simAbortDef hP roMode allowRevealDh hybridCheck A.run secb
      (ActiveDefState.empty S) (defInv_empty P (activeMSend S b)) (isDeadRich_empty false)
    simpa [hFill0] using hSim
  have hExpEq :
      (activePrfRichRun P b roMode allowRevealDh A >>= fun (secb, b', finalSt, finalMeta) =>
        if finalMeta.badPk || finalMeta.badDh2 then $ᵗ Bool
        else if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool) =ᵈ
      ($ᵗ Bool : ProbComp Bool) := by
    have hRewrite :
        (activePrfRichRun P b roMode allowRevealDh A >>= fun (secb, b', finalSt, finalMeta) =>
          if finalMeta.badPk || finalMeta.badDh2 then $ᵗ Bool
          else if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool) =
        ($ᵗ Bool >>= fun secb =>
          richOutcome P b roMode allowRevealDh hybridCheck A secb >>= fun ob =>
            match ob with | none => $ᵗ Bool | some b' => pure (b' == secb)) := by
      unfold activePrfRichRun richOutcome
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun secb => bind_congr fun ⟨b', finalSt, finalMeta⟩ => ?_
      cases finalMeta.badPk <;> cases finalMeta.badDh2 <;> cases activeAllTestedClean hybridCheck finalSt <;> simp
    rw [hRewrite]
    refine (evalDistEq_bind_right_of_mem_support ($ᵗ Bool) fun secb _ =>
      (hOutIndep secb).bind_left _).trans ?_
    refine (evalDistEq_bind_bind_swap ($ᵗ Bool)
      (simAbortDef P (activeMSend S b) roMode allowRevealDh hybridCheck A.run (ActiveDefState.empty S)) _).trans ?_
    refine (evalDistEq_bind_right_of_mem_support _ fun ob _ => ?_).trans (evalDistEq_bind_const _ _)
    cases ob with
    | none => exact evalDistEq_bind_const ($ᵗ Bool) ($ᵗ Bool)
    | some b' =>
        have hBeq : (do let a ← ($ᵗ Bool : ProbComp Bool); pure (b' == a)) =
            (fun a => a == b') <$> ($ᵗ Bool : ProbComp Bool) := by
          rw [map_eq_bind_pure_comp]; congr 1; funext a; cases a <;> cases b' <;> rfl
        rw [hBeq]
        exact evalDistEq_uniformBool_beq b'
  rw [hExpEq.evalDist_eq, boolBias_uniformBool]

/-- **Hop 4 (`F_M` final bound):**
`𝒟[F_M].boolBias ≤ (M_spk * (M_spk - 1)) / 2^256 + (M_send * (M_send - 1)) / 2^251`
(exact factor `1`, zero `badCt`, zero `InSecKemShCr`). -/
theorem active_hop4_prf_final_bound {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    let M := activeMSpk S b * activeMSend S b
    𝒟[activePrfHybridExp S P b roMode allowRevealDh hybridCheck A.1 M].boolBias ≤
      ((activeMSpk S b * (activeMSpk S b - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
      ((activeMSend S b * (activeMSend S b - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 := by
  dsimp only
  have hRich := evalDist_activePrfHybridM_eq_rich hP roMode allowRevealDh hybridCheck A
  dsimp only at hRich
  rw [hRich.evalDist_eq]
  have hAbort := boolBias_le_pr_bad_of_aborted_zero (activePrfRichRun P b roMode allowRevealDh A.1)
    (fun p => p.2.2.2.badPk || p.2.2.2.badDh2)
    (fun (secb, b', finalSt, _) => if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool)
    (active_hop4_noBad_boolBias_eq_zero hP roMode allowRevealDh hybridCheck A.1)
  refine hAbort.trans ?_
  calc 𝒟[activePrfRichRun P b roMode allowRevealDh A.1 >>= fun p => pure (p.2.2.2.badPk || p.2.2.2.badDh2)] {true}
      ≤ 𝒟[activePrfRichRun P b roMode allowRevealDh A.1 >>= fun (_, _, _, m) => pure m.badPk] {true} +
        𝒟[activePrfRichRun P b roMode allowRevealDh A.1 >>= fun (_, _, _, m) => pure m.badDh2] {true} :=
        pr_or_le_add (activePrfRichRun P b roMode allowRevealDh A.1)
          (fun (_, _, _, m) => m.badPk) (fun (_, _, _, m) => m.badDh2)
    _ ≤ ((activeMSpk S b * (activeMSpk S b - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        ((activeMSend S b * (activeMSend S b - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 :=
        add_le_add (pr_rich_badPk_le hP roMode allowRevealDh A) (pr_rich_badDh2_le hP roMode allowRevealDh A)

/-! ## §4. Master 3-Mode Active Security Theorem & Mode Corollaries -/

private theorem activeMSpk_le_activeSpkCount (S : Setup) (b : QueryBudget) :
    activeMSpk S b ≤ activeSpkCount S b.q_on := by
  unfold activeMSpk ActiveProgs.activeMOn activeSpkCount
  omega

private theorem activeMSend_le_activeSendCount (S : Setup) (b : QueryBudget) :
    activeMSend S b ≤ activeSendCount S b.q_on := by
  unfold activeMSend ActiveProgs.activeMOn activeSendCount
  omega

private theorem activeMSpk_le_N_spk_tot (S : Setup) (b : QueryBudget) :
    activeMSpk S b ≤ S.N_spk_tot := Nat.min_le_right _ _

private theorem activeMSend_le_N_send_tot (S : Setup) (b : QueryBudget) :
    activeMSend S b ≤ S.N_send_tot := Nat.min_le_right _ _

/-- **Master 3-mode active creation-order HNDL security theorem:**
for every `roMode allowRevealDh hybridCheck : Bool` and every bounded adversary
`A : BoundedAdv (KeyIndAdversary S) b`, the real-HKDF handshake advantage `𝒟[hndlModeExp ...].boolBias`
is bounded verbatim by `pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ` evaluated at the native
`pqAtomicOps` DSL reductions `dslKemCcaAdv` and `dslHkdfPrfAdv` (with `epsKemShCr = 0`). -/
theorem hndlMode_security_active {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[hndlModeExp S P roMode allowRevealDh hybridCheck A.1].boolBias ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
        (KemIndCca P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1))
        (HkdfPrf P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1))
        0 := by
  by_cases hM0 : activeMSpk S b * activeMSend S b = 0
  · rw [hndlMode_boolBias_eq_zero_of_M_eq_zero roMode allowRevealDh hybridCheck hM0 A]
    exact bot_le
  · have hSpkPos : 0 < activeMSpk S b := Nat.pos_of_ne_zero (fun h => hM0 (by simp [h]))
    have hSendPos : 0 < activeMSend S b := Nat.pos_of_ne_zero (fun h => hM0 (by simp [h]))
    set M_spk := activeMSpk S b
    set M_send := activeMSend S b
    set M := M_spk * M_send
    set epsKem := KemIndCca P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1)
    set epsPrf := HkdfPrf P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1)
    have hHop0 := evalDist_hndlModeExp_eq_activeKemHybrid0 hP roMode allowRevealDh hybridCheck A
    have hHop2 := active_hop2_kemCca_bound hP hδ roMode allowRevealDh hybridCheck A hSpkPos hSendPos
    have hBridge := evalDist_activeKemHybridM_eq_activePrfHybrid0 hP roMode allowRevealDh hybridCheck A
    have hHop3 := active_hop3_hkdfPrf_bound hP roMode allowRevealDh hybridCheck A hSpkPos hSendPos
    have hHop4 := active_hop4_prf_final_bound hP roMode allowRevealDh hybridCheck A
    -- Chain `boolBias` via `boolBias_le_add_two_mul_boolDist` twice (Hop 2 + Hop 3)
    have hStep1 :
        𝒟[hndlModeExp S P roMode allowRevealDh hybridCheck A.1].boolBias ≤
          𝒟[activeKemHybridExp S P b roMode allowRevealDh hybridCheck A.1 M].boolBias +
            2 * ((M : ℝ≥0∞) * epsKem + (M : ℝ≥0∞) * δ) := by
      rw [hHop0.evalDist_eq]
      exact (boolBias_le_add_two_mul_boolDist _ _).trans
        (add_le_add le_rfl (mul_le_mul' le_rfl hHop2))
    have hStep2 :
        𝒟[activeKemHybridExp S P b roMode allowRevealDh hybridCheck A.1 M].boolBias ≤
          𝒟[activePrfHybridExp S P b roMode allowRevealDh hybridCheck A.1 M].boolBias +
            2 * ((M : ℝ≥0∞) * epsPrf) := by
      rw [hBridge.evalDist_eq]
      exact (boolBias_le_add_two_mul_boolDist _ _).trans
        (add_le_add le_rfl (mul_le_mul' le_rfl hHop3))
    have hSpkLe := activeMSpk_le_activeSpkCount S b
    have hSendLe := activeMSend_le_activeSendCount S b
    have hSpkTot := activeMSpk_le_N_spk_tot S b
    have hSendTot := activeMSend_le_N_send_tot S b
    have hMLeAct : (M : ℝ≥0∞) ≤ (activeSpkCount S b.q_on : ℝ≥0∞) * (activeSendCount S b.q_on : ℝ≥0∞) := by
      simp only [M, Nat.cast_mul]; exact mul_le_mul' (Nat.cast_le.mpr hSpkLe) (Nat.cast_le.mpr hSendLe)
    have hMLeTot : (M : ℝ≥0∞) ≤ (S.N_send_tot : ℝ≥0∞) * (S.N_spk_tot : ℝ≥0∞) := by
      simp only [M, Nat.cast_mul, mul_comm (M_spk : ℝ≥0∞)]
      exact mul_le_mul' (Nat.cast_le.mpr hSendTot) (Nat.cast_le.mpr hSpkTot)
    have hPkLe : ((M_spk * (M_spk - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 ≤
        ((activeSpkCount S b.q_on * (activeSpkCount S b.q_on - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 := by
      gcongr
    have hDh2Le : ((M_send * (M_send - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 ≤
        ((activeSendCount S b.q_on * (activeSendCount S b.q_on - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 := by
      gcongr
    calc 𝒟[hndlModeExp S P roMode allowRevealDh hybridCheck A.1].boolBias
        ≤ 𝒟[activePrfHybridExp S P b roMode allowRevealDh hybridCheck A.1 M].boolBias +
            2 * ((M : ℝ≥0∞) * epsPrf) + 2 * ((M : ℝ≥0∞) * epsKem + (M : ℝ≥0∞) * δ) :=
          hStep1.trans (add_le_add hStep2 le_rfl)
      _ ≤ (((M_spk * (M_spk - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
            ((M_send * (M_send - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251) +
            2 * ((M : ℝ≥0∞) * epsPrf) + 2 * ((M : ℝ≥0∞) * epsKem + (M : ℝ≥0∞) * δ) :=
          add_le_add (add_le_add hHop4 le_rfl) le_rfl
      _ = 2 * (M : ℝ≥0∞) * epsKem + 2 * (M : ℝ≥0∞) * epsPrf +
            ((M_spk * (M_spk - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
            ((M_send * (M_send - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
            2 * (M : ℝ≥0∞) * δ := by ring
      _ ≤ 2 * ((activeSpkCount S b.q_on : ℝ≥0∞) * (activeSendCount S b.q_on : ℝ≥0∞)) * epsKem +
            2 * ((activeSpkCount S b.q_on : ℝ≥0∞) * (activeSendCount S b.q_on : ℝ≥0∞)) * epsPrf +
            ((activeSpkCount S b.q_on * (activeSpkCount S b.q_on - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
            ((activeSendCount S b.q_on * (activeSendCount S b.q_on - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
            2 * ((S.N_send_tot : ℝ≥0∞) * (S.N_spk_tot : ℝ≥0∞)) * δ := by
          gcongr
      _ = pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ epsKem epsPrf 0 := by
          unfold pqxdhHndlKeyIndAdvantageBoundActiveδ pqxdhHndlKeyIndBoundActive kemDecapsFailureTerm
          simp only [mul_zero, add_zero]
          ring

/-- Mode 1 corollary (`KeyInd1KeyHndl`: `roMode = false`, `allowRevealDh = true`, `hybridCheck = false`). -/
theorem keyInd1KeyHndl_le_active {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    KeyInd1KeyHndl S P A.1 ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
        (KemIndCca P (dslKemCcaAdv S b false true false A.1))
        (HkdfPrf P (dslHkdfPrfAdv S b false true false A.1))
        0 := by
  unfold KeyInd1KeyHndl
  rw [← hndlModeExp_eq_keyInd1KeyHndl]
  exact hndlMode_security_active hP hδ false true false A

/-- Mode 2 corollary (`KeyInd1KeyHybrid`: `roMode = true`, `allowRevealDh = false`, `hybridCheck = true`). -/
theorem keyInd1KeyHybrid_le_active {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    KeyInd1KeyHybrid S P A.1 ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
        (KemIndCca P (dslKemCcaAdv S b true false true A.1))
        (HkdfPrf P (dslHkdfPrfAdv S b true false true A.1))
        0 := by
  unfold KeyInd1KeyHybrid
  rw [← hndlModeExp_eq_keyInd1KeyHybrid]
  exact hndlMode_security_active hP hδ true false true A

/-- Mode 3 corollary (`CompCli` HNDL: `roMode = true`, `allowRevealDh = true`, `hybridCheck = false`). -/
theorem compCliHndl_le_active {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExp S P A.1].boolBias ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
        (KemIndCca P (dslKemCcaAdv S b true true false A.1))
        (HkdfPrf P (dslHkdfPrfAdv S b true true false A.1))
        0 := by
  rw [← hndlModeExp_eq_compCliHndl]
  exact hndlMode_security_active hP hδ true true false A

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4
