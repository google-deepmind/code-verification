/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Spqr.BrokenDhPqReduction -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.Spqr.Defs
public import Computational.Proofs.Hndl.Spqr.SingleUseBase
import Computational.Proofs.GameHop.Rnd
import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# Classical DDH Branch, Hybrid `min` Combinator, and Multi-Epoch (`q_ep`) Hybrid Bounds

Proves:
1. **Classical DDH + `ClassicalKdfPrf` Branch (`hybridCkaAdvantage_le_classical`):**
   Requiring ONLY `D.Commutes` (and ZERO security/correctness assumption on `K : MlKem`),
   `CKA.advantage (hybridCkaScheme D K kdf) 1 tStar A`
     `≤ dhDdhAdvantage D (redDhDdh D K kdf tStar A)`
     `+ (classicalKdfPrf kdf).prfAdvantage (redClassicalKdfPrf D K kdf tStar A)`.
   Both reductions are explicit, straight-line, and non-rewinding, and `redClassicalKdfPrf`
   makes at most `1` PRF query (`redClassicalKdfPrf_at_most_one_query`).
2. **Single-Epoch Hybrid `min` Combinator (`hybridCkaAdvantage_le_min`).**
3. **Multi-Epoch Hybrid Bounds over `q_ep` Epochs** (`multiEpochRevealDhAdvantage_le_pq`,
   `multiEpochRevealDhAdvantage_le_mul_pq`, `multiEpochHybridAdvantage_le_classical`,
   `multiEpochHybridAdvantage_le_sum_min`, `multiEpochHybridAdvantage_le_min`).
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.Spqr.ClassicalAndHybridMin

open OracleSpec OracleComp
open scoped ENNReal BigOperators
open CryptoGames (CKAScheme MACScheme Party)
open CryptoGames.CKA (DHFun GameState dhScheme)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open Computational.Proofs.GameHop.Rnd (evalDistEq_uniformSample_prod)
open Computational.Proofs.Hndl.Spqr.Defs
  (MlKemSeed MlKemRand MlKemPk MlKemDk MlKemCt MlKemSS defaultMlKemCt defaultMlKemSS
   mlkemKeyGen mlkemEncapsTotal KemState
   HybridKey HybridState HybridCoins HybridMsg hybridCkaScheme
   mlkemIndCcaAdvantage spqrKdfPrf classicalKdfPrf
   DhDdhAdv dhDdhBranch dhDdhAdvantage dhDdhAdvantage_eq_boolDist
   RevealDhSpec RevealDhAdversary RevealDhState liftCkaImpl revealDhChallImpl
   revealDhExposureImpl revealDhOracleImpl revealDhBranch
   revealDhAdvantage revealDhAdvantage_eq_boolDist liftToRevealDh
   MultiEpochRevealDhSpec MultiEpochHybridSpec MultiEpochRevealDhAdv MultiEpochHybridAdv
   multiEpochHybridImpl multiEpochRevealDhHybrid multiEpochRevealDhAdvantage
   multiEpochRevealDhAdvantage_eq_boolDist liftMultiToRevealDh multiEpochHybridAdvantage)
open Computational.Proofs.Hndl.Spqr.SingleUseBase
  (boolDist_triangle boolDist_telescope
   evalDistEq_simulateQ_run'_of_rel evalDistEq_simulateQ_run'_of_map eager_eq_lazy_single_use
   evalDistEq_uniformSample_hybridCoins
   party_sendsIn_iff_eq_senderOf party_other_sendsIn party_sendsIn_succ
   PingPongInv pingPongInv_init pingPongInv_afterSend pingPongInv_afterReceive
   not_sendsIn_of_canReceive RoleInv roleInv_init roleInv_afterSend roleInv_afterReceive
   simulateQ_simulateQ simulateQ_query_apply liftTarget_ofLift_map
   ckaAdvantage_zero liftM_stateT_run mem_support_liftTarget_ofLift_run liftCkaImpl_run
   evalDistEq_bind_swap evalDistEq_bind_const_sample isQueryBoundP_query_bind
   simulateQ_run'_flatten
   epoch_eq_max_of_canSend max_afterSend_le_succ max_afterReceive_eq
   max_update_ge_of_ge max_update_self_ge
   senderOf_other_sendsIn_pred eq_senderOf_other_of_sendsIn_pred senderOf_sendsIn_pred2)
open Computational.Proofs.Hndl.Spqr.BrokenDhPqReduction
  (liftProbTo simulateQ_stateT_liftProbTo isQueryBoundP_liftProbTo
   redMlKemCca redSpqrKdfPrf prfAdvantage_eq_boolDist
   revealDhAdvantage_le_pq hybridCkaAdvantage_le_pq)

/-! ## 1. Local Epoch-Threshold Utilities -/

private def usedCkaEpochGe {State Msg : Type} (bound : ℕ) (s : GameState State Msg) : Bool :=
  decide (bound ≤ max (s.epoch .A) (s.epoch .B))

private theorem usedCkaEpochGe_afterSend_eq {State Msg : Type} {bound : ℕ}
    {s : GameState State Msg} {P : Party} {γ : State} {T : Msg}
    (hcs : s.canSend P = true) (hne : s.epoch P + 1 ≠ bound) :
    usedCkaEpochGe bound (s.afterSend P γ T) = usedCkaEpochGe bound s := by
  have hm := epoch_eq_max_of_canSend hcs
  have hmax := max_afterSend_le_succ (γ := γ) (T := T) hcs
  unfold usedCkaEpochGe
  rw [hmax]
  by_cases h : bound ≤ max (s.epoch .A) (s.epoch .B) <;>
    simp [h, show bound ≤ max (s.epoch .A) (s.epoch .B) + 1 ↔ bound ≤ max (s.epoch .A) (s.epoch .B) by omega]

private theorem usedCkaEpochGe_afterSend_true {State Msg : Type} {bound : ℕ}
    {s : GameState State Msg} {P : Party} {γ : State} {T : Msg}
    (heq : s.epoch P + 1 = bound) :
    usedCkaEpochGe bound (s.afterSend P γ T) = true := by
  unfold usedCkaEpochGe GameState.afterSend
  dsimp only
  have hge := max_update_self_ge (epoch := s.epoch) (P := P) (n := s.epoch P + 1)
  simp only [decide_eq_true_eq]
  omega

private theorem usedCkaEpochGe_afterSend_of_ge {State Msg : Type} {bound : ℕ}
    {s : GameState State Msg} {P : Party} {γ : State} {T : Msg}
    (hge : bound ≤ max (s.epoch .A) (s.epoch .B)) :
    usedCkaEpochGe bound (s.afterSend P γ T) = true := by
  simpa [usedCkaEpochGe, GameState.afterSend] using
    max_update_ge_of_ge (P := P) (n := s.epoch P + 1) hge (Nat.le_succ _)

private theorem usedCkaEpochGe_afterReceive_eq {State Msg : Type} {bound : ℕ}
    {s : GameState State Msg} {P : Party} {γ : State} (hcr : s.canReceive P = true) :
    usedCkaEpochGe bound (s.afterReceive P γ) = usedCkaEpochGe bound s := by
  unfold usedCkaEpochGe
  rw [max_afterReceive_eq hcr]

private theorem usedCkaEpochGe_of_afterSend_false {State Msg : Type} {bound : ℕ}
    {s : GameState State Msg} {P : Party} {γ : State} {T : Msg}
    (hf : usedCkaEpochGe bound (s.afterSend P γ T) = false) :
    usedCkaEpochGe bound s = false := by
  by_contra h
  have hge : bound ≤ max (s.epoch .A) (s.epoch .B) := by
    have ht : usedCkaEpochGe bound s = true := Bool.eq_true_of_not_eq_false h
    simpa [usedCkaEpochGe] using ht
  exact absurd (usedCkaEpochGe_afterSend_of_ge (γ := γ) (T := T) hge) (by rw [hf]; decide)

private theorem canSend_of_or_false {State Msg : Type} {s : GameState State Msg} {P : Party}
    {b : Bool} (h : (!(s.canSend P) || b) = false) : s.canSend P = true := by
  cases hc : s.canSend P <;> simp only [hc, Bool.not_false, Bool.true_or, Bool.true_eq_false] at h ⊢

private theorem eq_of_not_canSend_or_bne_false {State Msg : Type} {s : GameState State Msg}
    {P : Party} {n : ℕ} (h : (!(s.canSend P) || s.epoch P + 1 != n) = false) :
    s.epoch P + 1 = n := by
  have hne : (s.epoch P + 1 != n) = false := by
    cases hb : (s.epoch P + 1 != n) <;> simp only [hb, Bool.or_true, Bool.true_eq_false] at h ⊢
  simpa [bne_iff_ne] using hne

private theorem party_eq_other_of_ne {P Q : Party} (h : P ≠ Q) : P = Q.other := by
  cases P <;> cases Q <;> first | exact absurd rfl h | rfl

/-! ## 2. Explicit Classical Reductions `redDhDdh` and `redClassicalKdfPrf` -/

section ClassicalReductions

variable {Sc Pt CKey : Type} [Zero Pt] [SampleableType Sc]

/-- Stateful oracle handler for `redDhDdh` (`1 ≤ tStar`), embedding the DDH triple `(A_pub, B_pub, Z)`
into epochs `tStar - 1` (or `init`) and `tStar` while running honest ML-KEM-768 throughout.
Tracks `lastX : Sc` (most recently sampled DH scalar) to compute epoch `tStar - 1`'s DH shared
secret `D.dh lastX A_pub` via `D.Commutes` without knowing `a`. -/
@[expose] def redDhDdhImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (xDummy : Sc) (A_pub B_pub Z : Pt) :
    QueryImpl (unifSpec + CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  let liftU := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc) ProbComp)
  let sendH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc) ProbComp) := QueryImpl.mk fun P => do
    let (s, lastX) ← get
    if !(s.canSend P) || s.epoch P + 1 == tStar then return none
    if decide (2 ≤ tStar) && (s.epoch P + 1 == tStar - 1) then
      let seed ← liftM ($ᵗ MlKemSeed : ProbComp MlKemSeed)
      let m ← liftM ($ᵗ MlKemRand : ProbComp MlKemRand)
      let kpNext := mlkemKeyGen K seed
      let kemOut := match (s.st P).2 with
        | .ek pk => mlkemEncapsTotal K pk m
        | .dk _ => (defaultMlKemCt, defaultMlKemSS)
      let dhVal : Pt := match (s.st P).1 with
        | .pub _ => D.dh lastX A_pub
        | .exp _ => 0
      let T : HybridMsg Pt := (A_pub, kpNext.1, kemOut.1)
      let I : CKey := kdf dhVal kemOut.2
      set (s.afterSend P (.exp xDummy, .dk kpNext.2) T, lastX)
      return some (T, I)
    else
      let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
      let out := cka.send (s.st P) r
      set (s.afterSend P out.1 out.2.1, r.1)
      return some out.2
  let sendAdvH : QueryImpl ((Party × HybridCoins Sc) →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc) ProbComp) := QueryImpl.mk fun ⟨P, r⟩ => do
    let (s, _) ← get
    if !(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar) then return none
    let out := cka.send (s.st P) r
    set (s.afterSend P out.1 out.2.1, r.1)
    return some out.2
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc) ProbComp) := QueryImpl.mk fun P => do
    let (s, lastX) ← get
    if !(s.canSend P) || s.epoch P + 1 != tStar then return none
    let seed ← liftM ($ᵗ MlKemSeed : ProbComp MlKemSeed)
    let m ← liftM ($ᵗ MlKemRand : ProbComp MlKemRand)
    let kpNext := mlkemKeyGen K seed
    let kemOut := match (s.st P).2 with
      | .ek pk => mlkemEncapsTotal K pk m
      | .dk _ => (defaultMlKemCt, defaultMlKemSS)
    let T : HybridMsg Pt := (B_pub, kpNext.1, kemOut.1)
    let I : CKey := kdf Z kemOut.2
    set (s.afterSend P (.exp xDummy, .dk kpNext.2) T, lastX)
    return some (T, I)
  let recvH : QueryImpl (Party →ₒ Option Unit)
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc) ProbComp) := QueryImpl.mk fun P => do
    let (s, lastX) ← get
    if !(s.canReceive P) then return none
    match s.lastMsg with
    | none => return none
    | some T =>
      set (s.afterReceive P (cka.receive (s.st P) T).1, lastX)
      return some ()
  let corrH : QueryImpl (Party →ₒ Option (HybridState Sc Pt))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc) ProbComp) := QueryImpl.mk fun P => do
    let (s, _) ← get
    if s.allowCorr tStar || s.finished 1 tStar P then return some (s.st P) else return none
  liftU + (sendH + sendAdvH + challH + recvH + corrH)

/-- Explicit, straight-line, non-rewinding DDH reduction against `D : DHFun Sc Pt` from any
standard ACD19 CKA adversary `A` against `hybridCkaScheme D K kdf`. -/
@[expose] def redDhDdh (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    DhDdhAdv Pt := fun A_pub B_pub Z => do
  if tStar == 0 then
    return false
  else
    let xDummy ← ($ᵗ Sc : ProbComp Sc)
    let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
    let initPair : GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc ←
      if tStar == 1 then
        let kp₀ := mlkemKeyGen K s₀
        pure ({ b := false,
                st := fun P => match P with
                  | .A => (.pub A_pub, .ek kp₀.1)
                  | .B => (.exp xDummy, .dk kp₀.2) }, xDummy)
      else do
        let x₀ ← ($ᵗ Sc : ProbComp Sc)
        pure (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) (x₀, s₀) false, x₀)
    (simulateQ (redDhDdhImpl D K kdf tStar xDummy A_pub B_pub Z) A).run' initPair

/-- Stateful oracle handler for `redClassicalKdfPrf`: identical to `CKA.oracleImpl` except at
challenge epoch `tStar`, where the epoch key is obtained from a single `MACScheme.evalQuery`
call on the ML-KEM shared secret `kemOut.2`. -/
@[expose] def redClassicalKdfPrfImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) :
    QueryImpl (unifSpec + CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) :=
  let cka := hybridCkaScheme D K kdf
  let liftU : QueryImpl unifSpec
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) := QueryImpl.mk fun u =>
    liftM (query (spec := unifSpec + MACScheme.prfSpec MlKemSS CKey) (.inl u) :
      OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey) _)
  let sendH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) := QueryImpl.mk fun P => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if !(s.canSend P) || s.epoch P + 1 == tStar then return none
    let r ← liftM (liftProbTo (S := MACScheme.prfSpec MlKemSS CKey)
      ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)))
    let out := cka.send (s.st P) r
    set (s.afterSend P out.1 out.2.1)
    return some out.2
  let sendAdvH : QueryImpl ((Party × HybridCoins Sc) →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) := QueryImpl.mk fun ⟨P, r⟩ => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if !(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar) then return none
    let out := cka.send (s.st P) r
    set (s.afterSend P out.1 out.2.1)
    return some out.2
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) := QueryImpl.mk fun P => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if !(s.canSend P) || s.epoch P + 1 != tStar then return none
    let r ← liftM (liftProbTo (S := MACScheme.prfSpec MlKemSS CKey)
      ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)))
    let out := cka.send (s.st P) r
    let kemSS := match (s.st P).2 with
      | .ek pk => (mlkemEncapsTotal K pk r.2.2).2
      | .dk _ => defaultMlKemSS
    set (s.afterSend P out.1 out.2.1)
    let I ← liftM (MACScheme.evalQuery (Input := MlKemSS) (Tag := CKey) kemSS)
    return some (out.2.1, I)
  let recvH : QueryImpl (Party →ₒ Option Unit)
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) := QueryImpl.mk fun P => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if !(s.canReceive P) then return none
    match s.lastMsg with
    | none => return none
    | some T =>
      set (s.afterReceive P (cka.receive (s.st P) T).1)
      return some ()
  let corrH : QueryImpl (Party →ₒ Option (HybridState Sc Pt))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) := QueryImpl.mk fun P => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if s.allowCorr tStar || s.finished 1 tStar P then return some (s.st P) else return none
  liftU + (sendH + sendAdvH + challH + recvH + corrH)

/-- Explicit, straight-line, non-rewinding `ClassicalKdfPrf` reduction making at most `1` PRF query. -/
@[expose] def redClassicalKdfPrf (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey) Bool := do
  if tStar == 0 then
    return false
  else
    let k ← liftProbTo (S := MACScheme.prfSpec MlKemSS CKey)
      ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
    (simulateQ (redClassicalKdfPrfImpl D K kdf tStar) A).run'
      (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)

/-- `redClassicalKdfPrf` makes at most `1` PRF query for EVERY CKA adversary `A`. -/
theorem redClassicalKdfPrf_at_most_one_query (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    OracleComp.IsQueryBoundP (redClassicalKdfPrf D K kdf tStar A) (fun q => q.isRight) 1 := by
  unfold redClassicalKdfPrf
  by_cases h0 : tStar == 0
  · simp [h0]
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  have htPos : 1 ≤ tStar := by
    have : tStar ≠ 0 := by simpa using h0
    omega
  have haux : ∀
    {α : Type}
      (oa : OracleComp (unifSpec + CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) α)
      (s : GameState (HybridState Sc Pt) (HybridMsg Pt)),
      OracleComp.IsQueryBoundP ((simulateQ (redClassicalKdfPrfImpl D K kdf tStar) oa).run s)
        (fun q => q.isRight) (if usedCkaEpochGe tStar s then 0 else 1) := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro _
      simp
    | query_bind t k ih =>
      intro s; simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
      change OracleComp.IsQueryBoundP (((redClassicalKdfPrfImpl D K kdf tStar t).run s) >>= fun p =>
        (simulateQ (redClassicalKdfPrfImpl D K kdf tStar) (k p.1)).run p.2) _ _
      rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
      · simp only [redClassicalKdfPrfImpl, QueryImpl.add_apply_inl, liftM_stateT_run, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind]
        exact ⟨Or.inl (by simp), fun r => ih r s⟩
      · simp only [redClassicalKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind]
        cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar)
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
            StateT.run_pure, pure_bind, bind_assoc]
          have hcs := canSend_of_or_false h1; have hne : s.epoch P + 1 ≠ tStar := by
            intro he
            simp [he] at h1
          exact (OracleComp.isQueryBoundP_bind
            (isQueryBoundP_liftProbTo (S := MACScheme.prfSpec MlKemSS CKey) ($ᵗ (HybridCoins Sc) : ProbComp _) 0)
            (m := if usedCkaEpochGe tStar s = true then 0 else 1) fun _ _ =>
              by rw [← usedCkaEpochGe_afterSend_eq hcs hne]; exact ih _ _).mono (by omega)
        · simp only [↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
      · simp only [redClassicalKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind]
        cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar))
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
          have hcs := canSend_of_or_false h1; have hle : s.epoch P + 1 + 2 ≤ tStar := by
            by_contra h
            simp [h] at h1
          rw [← usedCkaEpochGe_afterSend_eq hcs (by omega)]
          exact ih _ _
        · simp only [↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
      · simp only [redClassicalKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind]
        cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar)
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
            StateT.run_pure, pure_bind, bind_assoc]
          have hcs := canSend_of_or_false h1; have heq := eq_of_not_canSend_or_bne_false h1; have hm :=
            epoch_eq_max_of_canSend hcs
          rw [show usedCkaEpochGe tStar s = false by unfold usedCkaEpochGe; simp; omega]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (OracleComp.isQueryBoundP_bind
            (isQueryBoundP_liftProbTo (S := MACScheme.prfSpec MlKemSS CKey)
              ($ᵗ (HybridCoins Sc) : ProbComp _) 0) (m := 1) fun r _ => by
            change OracleComp.IsQueryBoundP
              ((query (spec := unifSpec + MACScheme.prfSpec MlKemSS CKey) (.inr _) : OracleComp _ CKey) >>= _) _ 1
            rw [isQueryBoundP_query_bind]
            refine ⟨Or.inr (by omega), fun I => ?_⟩
            have hih :=
              ih (some (((hybridCkaScheme D K kdf).send (s.st P) r).2.1, I))
                (s.afterSend P ((hybridCkaScheme D K kdf).send (s.st P) r).1
                  ((hybridCkaScheme D K kdf).send (s.st P) r).2.1)
            rwa [usedCkaEpochGe_afterSend_true heq] at hih).mono (by omega)
        · simp only [↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
      · simp only [redClassicalKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind]
        cases hcr : s.canReceive P
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
        cases s.lastMsg
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind]
          rw [← usedCkaEpochGe_afterReceive_eq hcr]
          exact ih _ _
      · simp only [redClassicalKdfPrfImpl, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (s.allowCorr tStar || s.finished 1 tStar P) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih (some (s.st P)) s
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
  exact (OracleComp.isQueryBoundP_bind
    (isQueryBoundP_liftProbTo (S := MACScheme.prfSpec MlKemSS CKey) ($ᵗ (HybridKey Sc) : ProbComp _) 0)
      (m := 1) fun k _ => by
    change OracleComp.IsQueryBoundP (Prod.fst <$> (simulateQ (redClassicalKdfPrfImpl D K kdf tStar) A).run _) _ 1
    refine (OracleComp.isQueryBoundP_map_iff _ _ _).mpr ?_
    have h := haux A (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)
    rwa [show usedCkaEpochGe tStar (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false) =
      false by unfold usedCkaEpochGe CryptoGames.CKA.initState; simp; omega] at h).mono (by omega)

end ClassicalReductions

/-! ## 3. Classical DDH + `ClassicalKdfPrf` Two-Hop Proof -/

section ClassicalProof

variable {Sc Pt CKey : Type} [Zero Pt] [SampleableType Sc]

private def ckaBranch [SampleableType CKey] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (b : Bool)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    ProbComp Bool := do
  let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp)
    + CryptoGames.CKA.oracleImpl (hybridCkaScheme D K kdf) 1 tStar
  (simulateQ impl A).run' (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b)

private theorem ckaAdvantage_eq_boolDist [SampleableType CKey] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    CryptoGames.CKA.advantage (hybridCkaScheme D K kdf) 1 tStar A =
      𝒟[ckaBranch D K kdf tStar true A].boolDist 𝒟[ckaBranch D K kdf tStar false A] := by
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
  unfold CryptoGames.CKA.advantage CryptoGames.CKA.game ckaBranch
  congr 2; refine bind_congr fun b => by cases b <;> simp

/-- Unified CKA oracle handler parameterized by custom `sendH` and `challH`. -/
private def ckaCustomImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (sendH challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp)) :
    QueryImpl (unifSpec + CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp)
  + (sendH + CryptoGames.CKA.sendWithAdversaryCoinsImpl cka tStar + challH
    + CryptoGames.CKA.receiveImpl cka
    + (CryptoGames.CKA.corrImpl (State := HybridState Sc Pt) (Msg := HybridMsg Pt) 1 tStar))

private def ckaLazyChallH (D : DHFun Sc Pt) (K : MlKem) (tStar : ℕ)
    (challKey : Pt → MlKemSS → ProbComp CKey) :
    QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) := QueryImpl.mk fun P => do
  let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
  if !(s.canSend P) || s.epoch P + 1 != tStar then return none
  let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
  let dhOut := (dhScheme D).send (s.st P).1 r.1
  let kpNext := mlkemKeyGen K r.2.1
  let kemOut := match (s.st P).2 with
    | .ek pk => mlkemEncapsTotal K pk r.2.2
    | .dk _ => (defaultMlKemCt, defaultMlKemSS)
  let T : HybridMsg Pt := (dhOut.2.1, kpNext.1, kemOut.1)
  set (s.afterSend P (dhOut.1, .dk kpNext.2) T)
  let I ← liftM (challKey dhOut.2.2 kemOut.2)
  return some (T, I)

private def ckaEagerBChallH (D : DHFun Sc Pt) (K : MlKem) (tStar : ℕ)
    (challKey : Pt → MlKemSS → ProbComp CKey) (bSc : Sc) :
    QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) := QueryImpl.mk fun P => do
  let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
  if !(s.canSend P) || s.epoch P + 1 != tStar then return none
  let seed ← liftM ($ᵗ MlKemSeed : ProbComp MlKemSeed)
  let m ← liftM ($ᵗ MlKemRand : ProbComp MlKemRand)
  let dhOut := (dhScheme D).send (s.st P).1 bSc
  let kpNext := mlkemKeyGen K seed
  let kemOut := match (s.st P).2 with
    | .ek pk => mlkemEncapsTotal K pk m
    | .dk _ => (defaultMlKemCt, defaultMlKemSS)
  let T : HybridMsg Pt := (dhOut.2.1, kpNext.1, kemOut.1)
  set (s.afterSend P (dhOut.1, .dk kpNext.2) T)
  let I ← liftM (challKey dhOut.2.2 kemOut.2)
  return some (T, I)

private def ckaEagerASendH (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (aSc : Sc) :
    QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) := QueryImpl.mk fun P => do
  let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
  if !(s.canSend P) || s.epoch P + 1 == tStar then return none
  if decide (2 ≤ tStar) && (s.epoch P + 1 == tStar - 1) then
    let seed ← liftM ($ᵗ MlKemSeed : ProbComp MlKemSeed)
    let m ← liftM ($ᵗ MlKemRand : ProbComp MlKemRand)
    let out := (hybridCkaScheme D K kdf).send (s.st P) (aSc, (seed, m))
    set (s.afterSend P out.1 out.2.1)
    return some out.2
  else
    let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let out := (hybridCkaScheme D K kdf).send (s.st P) r
    set (s.afterSend P out.1 out.2.1)
    return some out.2

private def ckaLazyCustomImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (challKey : Pt → MlKemSS → ProbComp CKey) :=
  ckaCustomImpl D K kdf tStar
    (CryptoGames.CKA.sendImpl (hybridCkaScheme D K kdf) tStar)
    (ckaLazyChallH D K tStar challKey)

private def ckaLazyCustomBranch (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (challKey : Pt → MlKemSS → ProbComp CKey)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    ProbComp Bool := do
  let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
  (simulateQ (ckaLazyCustomImpl D K kdf tStar challKey) A).run'
    (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)

private def ckaEagerBImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (challKey : Pt → MlKemSS → ProbComp CKey) (bSc : Sc) :=
  ckaCustomImpl D K kdf tStar
    (CryptoGames.CKA.sendImpl (hybridCkaScheme D K kdf) tStar)
    (ckaEagerBChallH D K tStar challKey bSc)

private def ckaEagerABImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (challKey : Pt → MlKemSS → ProbComp CKey) (aSc bSc : Sc) :=
  ckaCustomImpl D K kdf tStar
    (ckaEagerASendH D K kdf tStar aSc)
    (ckaEagerBChallH D K tStar challKey bSc)

/-- Unified equivalence of `ckaLazyCustomBranch` with `ckaBranch` for both `b = false` and `b = true`. -/
private theorem ckaLazyCustom_eq_ckaBranch [SampleableType CKey] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (b : Bool)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    ckaLazyCustomBranch D K kdf tStar
        (if b then fun _ _ => ($ᵗ CKey : ProbComp CKey) else fun dh ss => pure (kdf dh ss)) A =ᵈ
      ckaBranch D K kdf tStar b A := by
  unfold ckaLazyCustomBranch ckaBranch
  refine EvalDistEq.bind_right _ fun k => ?_
  let φ : GameState (HybridState Sc Pt) (HybridMsg Pt) → GameState (HybridState Sc Pt) (HybridMsg Pt) :=
    fun s => { s with b }
  refine evalDistEq_simulateQ_run'_of_map _ _ (fun _ => True) φ (fun _ _ _ _ _ => trivial) (fun t s _ => ?_) A trivial
  rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
  · exact liftTarget_ofLift_map φ u s
  · simp only [ckaLazyCustomImpl, ckaCustomImpl, CryptoGames.CKA.oracleImpl, CryptoGames.CKA.sendImpl,
      QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    rw [show (φ s).canSend P = s.canSend P from rfl, show (φ s).epoch P = s.epoch P from rfl]
    split_ifs <;> simp [φ, GameState.afterSend]
  · simp only [ckaLazyCustomImpl, ckaCustomImpl, CryptoGames.CKA.oracleImpl,
      CryptoGames.CKA.sendWithAdversaryCoinsImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      StateT.run_bind, StateT.run_get, pure_bind]
    rw [show (φ s).canSend P = s.canSend P from rfl, show (φ s).epoch P = s.epoch P from rfl]
    split_ifs <;> simp [φ, GameState.afterSend]
  · simp only [ckaLazyCustomImpl, ckaCustomImpl, ckaLazyChallH, CryptoGames.CKA.oracleImpl,
      CryptoGames.CKA.challImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
      StateT.run_get, pure_bind]
    rw [show (φ s).canSend P = s.canSend P from rfl, show (φ s).epoch P = s.epoch P from rfl]
    by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
    · simp [h1, φ]
    cases b <;> simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
      StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_bind, map_pure, φ]
    · exact EvalDistEq.bind_right _ fun _ => by cases hst : (s.st P).2 <;> simp [hst, hybridCkaScheme,
                                                 GameState.afterSend]
    · exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
        by cases hst : (s.st P).2 <;> simp [hst, hybridCkaScheme, GameState.afterSend]
  · simp only [ckaLazyCustomImpl, ckaCustomImpl, CryptoGames.CKA.oracleImpl, CryptoGames.CKA.receiveImpl,
      QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    rw [show (φ s).canReceive P = s.canReceive P from rfl, show (φ s).lastMsg = s.lastMsg from rfl]
    cases s.canReceive P <;> [simp [φ]; (cases s.lastMsg <;> simp [φ, GameState.afterReceive])]
  · simp only [ckaLazyCustomImpl, ckaCustomImpl, CryptoGames.CKA.oracleImpl, CryptoGames.CKA.corrImpl,
      QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind]
    rw [show (φ s).allowCorr tStar = s.allowCorr tStar from rfl,
      show (φ s).finished 1 tStar P = s.finished 1 tStar P from rfl]
    split_ifs <;> simp [φ]

private theorem cka_usedEpochGe_send {D : DHFun Sc Pt} {K : MlKem} {kdf : Pt → MlKemSS → CKey}
    {tStar : ℕ} {P : Party} {s : GameState (HybridState Sc Pt) (HybridMsg Pt)}
    {z : Option (HybridMsg Pt × CKey) × GameState (HybridState Sc Pt) (HybridMsg Pt)}
    (hz : z ∈ support ((CryptoGames.CKA.sendImpl (hybridCkaScheme D K kdf) tStar P).run s)) :
    usedCkaEpochGe tStar z.2 = usedCkaEpochGe tStar s := by
  simp only [CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
      StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
    rcases hz with ⟨_, _, rfl⟩; exact usedCkaEpochGe_afterSend_eq (canSend_of_or_false h1)
                (by intro he; simp [he] at h1)
  · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; rfl

omit [SampleableType Sc] in
private theorem cka_usedEpochGe_sendAdv {D : DHFun Sc Pt} {K : MlKem} {kdf : Pt → MlKemSS → CKey}
    {tStar bound : ℕ} (hb : tStar - 1 ≤ bound) {P : Party} {r : HybridCoins Sc}
    {s : GameState (HybridState Sc Pt) (HybridMsg Pt)}
      {z : Option (HybridMsg Pt × CKey) × GameState (HybridState Sc Pt) (HybridMsg Pt)}
    (hz : z ∈ support ((CryptoGames.CKA.sendWithAdversaryCoinsImpl (hybridCkaScheme D K kdf) tStar (P, r)).run s)) :
    usedCkaEpochGe bound z.2 = usedCkaEpochGe bound s := by
  simp only [CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar))
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
      pure_bind, mem_support_pure_iff] at hz
    rcases hz with rfl; have hle : s.epoch P + 1 + 2 ≤ tStar := by
      by_contra h
      simp [h] at h1
    exact usedCkaEpochGe_afterSend_eq (canSend_of_or_false h1) (by omega)
  · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; rfl

omit [SampleableType Sc] in
private theorem cka_usedEpochGe_recv {D : DHFun Sc Pt} {K : MlKem} {kdf : Pt → MlKemSS → CKey}
    {bound : ℕ} {P : Party} {s : GameState (HybridState Sc Pt) (HybridMsg Pt)}
    {z : Option Unit × GameState (HybridState Sc Pt) (HybridMsg Pt)}
    (hz : z ∈ support ((CryptoGames.CKA.receiveImpl (hybridCkaScheme D K kdf) P).run s)) :
    usedCkaEpochGe bound z.2 = usedCkaEpochGe bound s := by
  simp only [CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases hcr : s.canReceive P; · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure,
    mem_support_pure_iff] at hz; rcases hz with rfl; rfl
  cases hm : s.lastMsg <;> simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;> rcases hz with rfl
  · rfl
  · exact usedCkaEpochGe_afterReceive_eq hcr

omit [Zero Pt] [SampleableType Sc] in
private theorem cka_usedEpochGe_corr {tStar : ℕ} {P : Party} {s : GameState (HybridState Sc Pt) (HybridMsg Pt)}
    {z : Option (HybridState Sc Pt) × GameState (HybridState Sc Pt) (HybridMsg Pt)}
    (hz : z ∈ support
      ((CryptoGames.CKA.corrImpl (State := HybridState Sc Pt) (Msg := HybridMsg Pt) 1 tStar P).run s)) : z.2 = s := by
  simp only [CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  split_ifs at hz <;> simp only [StateT.run_pure, mem_support_pure_iff] at hz <;> rcases hz with rfl <;> rfl

private theorem eager_eq_lazy_cka_chall {R : Type} [SampleableType R]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (lazyChall :
      QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
        (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp))
    (eagerChall : R →
      QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
        (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp))
    (hskip : ∀ r P s, (!(s.canSend P) || s.epoch P + 1 != tStar) = true → (eagerChall r P).run s =
      pure (none, s) ∧ (lazyChall P).run s = pure (none, s))
    (huse : ∀ P s, (!(s.canSend P) || s.epoch P + 1 != tStar) = false →
      (do let r ← ($ᵗ R : ProbComp R); (eagerChall r P).run s) =ᵈ (lazyChall P).run s ∧
      ∀ r z, z ∈ support ((eagerChall r P).run s) → usedCkaEpochGe tStar z.2 = true)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) (k : HybridKey Sc) :
    let sendStd := CryptoGames.CKA.sendImpl (hybridCkaScheme D K kdf) tStar
    (do let r ← ($ᵗ R : ProbComp R)
        (simulateQ (ckaCustomImpl D K kdf tStar sendStd (eagerChall r)) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)) =ᵈ
      (simulateQ (ckaCustomImpl D K kdf tStar sendStd lazyChall) A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false) := by
  intro sendStd; let hL := ckaCustomImpl D K kdf tStar sendStd lazyChall; let hE (r : R) :=
                                                                            ckaCustomImpl D K kdf tStar sendStd
                                                                              (eagerChall r)
  have hOther :
    ∀ (t : (unifSpec + CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey).Domain),
      (∀ P, t ≠ .inr (.inl (.inl (.inr P)))) →
      ∀ r s, (hE r t).run s = (hL t).run s ∧ ∀ z ∈ support ((hL t).run s), usedCkaEpochGe tStar z.2 =
        usedCkaEpochGe tStar s := fun t hne r s => by
    rcases t with u | ((((P | ⟨P, r'⟩) | P) | P) | P)
    · exact ⟨by simp only [hE, hL, ckaCustomImpl, QueryImpl.add_apply_inl], fun z hz =>
                 by simp only [hL, ckaCustomImpl,
                     QueryImpl.add_apply_inl] at hz; rw [mem_support_liftTarget_ofLift_run hz]⟩
    · exact ⟨by simp only [hE, hL, ckaCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl],
                 fun z hz => by simp only [hL, ckaCustomImpl, QueryImpl.add_apply_inr,
                                 QueryImpl.add_apply_inl] at hz; exact cka_usedEpochGe_send hz⟩
    · exact ⟨by simp only [hE, hL, ckaCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl],
                 fun z hz => by simp only [hL, ckaCustomImpl, QueryImpl.add_apply_inr,
                                 QueryImpl.add_apply_inl] at hz; exact cka_usedEpochGe_sendAdv (by omega) hz⟩
    · exact absurd rfl (hne P)
    · exact ⟨by simp only [hE, hL, ckaCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl],
                 fun z hz => by simp only [hL, ckaCustomImpl, QueryImpl.add_apply_inr,
                                 QueryImpl.add_apply_inl] at hz; exact cka_usedEpochGe_recv hz⟩
    · exact ⟨by simp only [hE, hL, ckaCustomImpl, QueryImpl.add_apply_inr], fun z hz =>
                 by simp only [hL, ckaCustomImpl, QueryImpl.add_apply_inr] at hz; rw [cka_usedEpochGe_corr hz]⟩
  refine eager_eq_lazy_single_use hL hE (usedCkaEpochGe tStar) (fun r t s hu => ?_) (fun t s hu => ?_) A _
    (by unfold usedCkaEpochGe CryptoGames.CKA.initState; simp; omega)
  · by_cases hC : ∃ P, t = .inr (.inl (.inl (.inr P)))
    · rcases hC with ⟨P, rfl⟩
      have hge : tStar ≤ max (s.epoch .A) (s.epoch .B) := by simpa [usedCkaEpochGe] using hu
      have href : (!(s.canSend P) || s.epoch P + 1 != tStar) = true := by
        cases hcs : s.canSend P
        · simp
        have hm := epoch_eq_max_of_canSend hcs
        simp only [Bool.not_true, Bool.false_or, bne_iff_ne]
        omega
      obtain ⟨he, hl⟩ := hskip r P s href
      exact ⟨by simp only [hE, hL, ckaCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, he, hl],
                 fun z hz => by
        simp only [hL, ckaCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, hl,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact hu⟩
    · obtain ⟨heq, hpres⟩ := hOther t (fun P h => hC ⟨P, h⟩) r s; exact ⟨heq, fun z hz => (hpres z hz).trans hu⟩
  · by_cases hC : ∃ P, t = .inr (.inl (.inl (.inr P)))
    · rcases hC with ⟨P, rfl⟩
      cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar)
      · exact Or.inr (huse P s h1)
      · exact Or.inl fun r => let ⟨he, hl⟩ := hskip r P s h1;
          ⟨by simp only [hE, hL, ckaCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, he, hl],
               fun z hz => by
            simp only [hL, ckaCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, hl,
              mem_support_pure_iff] at hz; rcases hz with rfl; exact hu⟩
    · exact Or.inl fun r =>
        let ⟨heq, hpres⟩ := hOther t (fun P h => hC ⟨P, h⟩) r s; ⟨heq, fun z hz => (hpres z hz).trans hu⟩

private theorem ckaEagerB_eq_lazy (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (challKey : Pt → MlKemSS → ProbComp CKey)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) (k : HybridKey Sc) :
    (do let bSc ← ($ᵗ Sc : ProbComp Sc)
        (simulateQ (ckaEagerBImpl D K kdf tStar challKey bSc) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)) =ᵈ
      (simulateQ (ckaLazyCustomImpl D K kdf tStar challKey) A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false) :=
  eager_eq_lazy_cka_chall D K kdf tStar ht _ _
    (fun _ _ _ h1 => by simp only [ckaEagerBChallH, ckaLazyChallH, StateT.run_bind, StateT.run_get,
                         pure_bind, h1, ↓reduceIte, StateT.run_pure]; exact ⟨trivial, trivial⟩)
    (fun P s h1 => by
      have heq := eq_of_not_canSend_or_bne_false h1; refine ⟨?_, fun _ z hz => ?_⟩
      · simp only [ckaEagerBChallH, ckaLazyChallH, StateT.run_bind, StateT.run_get, pure_bind, h1,
          Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc]
        refine EvalDistEq.trans ?_ ((evalDistEq_uniformSample_hybridCoins (Sc := Sc)).bind_left _).symm
        simp only [bind_assoc, pure_bind]
        exact EvalDistEq.rfl
      · simp only [ckaEagerBChallH, StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true,
          ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc,
          mem_support_bind_iff, mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, _, _, _, _, rfl⟩; exact usedCkaEpochGe_afterSend_true heq) A k

private theorem ckaEagerZ_eq_lazy [SampleableType Pt] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) (k : HybridKey Sc) :
    (do let Z ← ($ᵗ Pt : ProbComp Pt)
        (simulateQ (ckaLazyCustomImpl D K kdf tStar (fun _ ss => pure (kdf Z ss))) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)) =ᵈ
      (simulateQ
        (ckaLazyCustomImpl D K kdf tStar
          (fun _ ss =>
            do let Z ← ($ᵗ Pt : ProbComp Pt); pure (kdf Z ss))) A).run'
                                              (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false) :=
  eager_eq_lazy_cka_chall D K kdf tStar ht _ _
    (fun _ _ _ h1 => by simp only [ckaLazyChallH, StateT.run_bind, StateT.run_get, pure_bind, h1,
                         ↓reduceIte, StateT.run_pure]; exact ⟨trivial, trivial⟩)
    (fun P s h1 => by
      have heq := eq_of_not_canSend_or_bne_false h1; refine ⟨?_, fun _ z hz => ?_⟩
      · simp only [ckaLazyChallH, StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true,
          ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc]
        exact evalDistEq_bind_swap _ _ _
      · simp only [ckaLazyChallH, StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true,
          ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc,
          mem_support_bind_iff, mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact usedCkaEpochGe_afterSend_true heq) A k

private theorem ckaEagerAB_eq_eagerB (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht2 : 2 ≤ tStar) (challKey : Pt → MlKemSS → ProbComp CKey)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
      (k : HybridKey Sc) (bSc : Sc) :
    (do let aSc ← ($ᵗ Sc : ProbComp Sc)
        (simulateQ (ckaEagerABImpl D K kdf tStar challKey aSc bSc) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)) =ᵈ
      (simulateQ (ckaEagerBImpl D K kdf tStar challKey bSc) A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false) := by
  let hL := ckaEagerBImpl D K kdf tStar challKey bSc
  let hE (aSc : Sc) := ckaEagerABImpl D K kdf tStar challKey aSc bSc
  have hOther :
    ∀ (t : (unifSpec + CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey).Domain),
      (∀ P, t ≠ .inr (.inl (.inl (.inl (.inl P))))) → (∀ P, t ≠ .inr (.inl (.inl (.inr P)))) →
      ∀ aSc s, (hE aSc t).run s =
        (hL t).run s ∧ ∀ z ∈ support ((hL t).run s), usedCkaEpochGe (tStar - 1) z.2 =
          usedCkaEpochGe (tStar - 1) s := fun t hns hnc aSc s => by
    rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · exact ⟨by simp only [hE, hL, ckaEagerABImpl, ckaEagerBImpl, ckaCustomImpl, QueryImpl.add_apply_inl],
                 fun z hz =>
                   by simp only [hL, ckaEagerBImpl, ckaCustomImpl,
                       QueryImpl.add_apply_inl] at hz; rw [mem_support_liftTarget_ofLift_run hz]⟩
    · exact absurd rfl (hns P)
    · exact ⟨by simp only [hE, hL, ckaEagerABImpl, ckaEagerBImpl, ckaCustomImpl, QueryImpl.add_apply_inr,
                 QueryImpl.add_apply_inl], fun z hz => by simp only [hL, ckaEagerBImpl, ckaCustomImpl,
                                                           QueryImpl.add_apply_inr,
                                                           QueryImpl.add_apply_inl] at hz; exact
                                                             cka_usedEpochGe_sendAdv le_rfl hz⟩
    · exact absurd rfl (hnc P)
    · exact ⟨by simp only [hE, hL, ckaEagerABImpl, ckaEagerBImpl, ckaCustomImpl, QueryImpl.add_apply_inr,
                 QueryImpl.add_apply_inl], fun z hz => by simp only [hL, ckaEagerBImpl, ckaCustomImpl,
                                                           QueryImpl.add_apply_inr,
                                                           QueryImpl.add_apply_inl] at hz; exact
                                                             cka_usedEpochGe_recv hz⟩
    · exact ⟨by simp only [hE, hL, ckaEagerABImpl, ckaEagerBImpl, ckaCustomImpl, QueryImpl.add_apply_inr],
                 fun z hz =>
                   by simp only [hL, ckaEagerBImpl, ckaCustomImpl,
                       QueryImpl.add_apply_inr] at hz; rw [cka_usedEpochGe_corr hz]⟩
  refine eager_eq_lazy_single_use hL hE (usedCkaEpochGe (tStar - 1)) (fun aSc t s hu => ?_) (fun t s hu => ?_) A _
    (by unfold usedCkaEpochGe CryptoGames.CKA.initState; simp; omega)
  · have hge : tStar - 1 ≤ max (s.epoch .A) (s.epoch .B) := by simpa [usedCkaEpochGe] using hu
    by_cases hS : ∃ P, t = .inr (.inl (.inl (.inl (.inl P))))
    · rcases hS with ⟨P, rfl⟩; refine ⟨?_, fun z hz => ?_⟩
      · simp only [hE, hL, ckaEagerABImpl, ckaEagerBImpl, ckaCustomImpl, ckaEagerASendH,
          QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.CKA.sendImpl, StateT.run_bind,
          StateT.run_get, pure_bind]
        cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar)
        · have hm := epoch_eq_max_of_canSend (canSend_of_or_false h1)
          simp only [show (s.epoch P + 1 == tStar - 1) = false by simp only [beq_eq_false_iff_ne]; omega,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
      · simp only [hL, ckaEagerBImpl, ckaCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact usedCkaEpochGe_afterSend_of_ge hge
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact hu
    · by_cases hC : ∃ P, t = .inr (.inl (.inl (.inr P)))
      · rcases hC with ⟨P, rfl⟩
        refine ⟨by simp only [hE, hL, ckaEagerABImpl, ckaEagerBImpl, ckaCustomImpl, QueryImpl.add_apply_inr,
                    QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [hL, ckaEagerBImpl, ckaCustomImpl, ckaEagerBChallH, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, _, _, _, _, rfl⟩; exact usedCkaEpochGe_afterSend_of_ge hge
      · obtain ⟨heq, hpres⟩ :=
          hOther t (fun P h => hS ⟨P, h⟩) (fun P h => hC ⟨P, h⟩) aSc s; exact ⟨heq, fun z hz => (hpres z hz).trans hu⟩
  · have hlt : max (s.epoch .A) (s.epoch .B) < tStar - 1 := by
      have : ¬(tStar - 1 ≤ max (s.epoch .A) (s.epoch .B)) := by simpa [usedCkaEpochGe] using hu
      omega
    by_cases hS : ∃ P, t = .inr (.inl (.inl (.inl (.inl P))))
    · rcases hS with ⟨P, rfl⟩
      cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar)
      · cases h2 : (s.epoch P + 1 == tStar - 1)
        · refine Or.inl fun _ =>
            ⟨by simp only [hE, hL, ckaEagerABImpl, ckaEagerBImpl, ckaCustomImpl, ckaEagerASendH,
                 QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.CKA.sendImpl, StateT.run_bind,
                   StateT.run_get, pure_bind, h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte], fun z hz => ?_⟩
          simp only [hL, ckaEagerBImpl, ckaCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true,
            ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc,
            mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact
                      (usedCkaEpochGe_afterSend_eq (canSend_of_or_false h1) (by intro he; simp [he] at h2)).trans hu
        · refine Or.inr ⟨?_, fun aSc z hz => ?_⟩
          · simp only [hE, hL, ckaEagerABImpl, ckaEagerBImpl, ckaCustomImpl, ckaEagerASendH,
              QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.CKA.sendImpl,
              StateT.run_bind, StateT.run_get, pure_bind, h1, h2, ht2, decide_true, Bool.true_and,
              Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
              bind_assoc]
            refine EvalDistEq.trans ?_ ((evalDistEq_uniformSample_hybridCoins (Sc := Sc)).bind_left _).symm
            simp only [bind_assoc, pure_bind]
            exact EvalDistEq.rfl
          · simp only [hE, ckaEagerABImpl, ckaCustomImpl, ckaEagerASendH, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, h1, h2, ht2,
              decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, _, _, rfl⟩; exact usedCkaEpochGe_afterSend_true (by simpa using h2)
      · exact Or.inl fun _ =>
          ⟨by simp only [hE, hL, ckaEagerABImpl, ckaEagerBImpl, ckaCustomImpl, ckaEagerASendH,
               QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.CKA.sendImpl, StateT.run_bind,
                 StateT.run_get, pure_bind, h1, ↓reduceIte], fun z hz => by
          simp only [hL, ckaEagerBImpl, ckaCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte,
            StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact hu⟩
    · by_cases hC : ∃ P, t = .inr (.inl (.inl (.inr P)))
      · rcases hC with ⟨P, rfl⟩
        exact Or.inl fun _ =>
          ⟨by simp only [hE, hL, ckaEagerABImpl, ckaEagerBImpl, ckaCustomImpl, QueryImpl.add_apply_inr,
               QueryImpl.add_apply_inl], fun z hz => by
          have hne : (s.epoch P + 1 != tStar) = true := by
            have : s.epoch P ≤ max (s.epoch .A) (s.epoch .B) := by cases P <;> simp
            simp only [bne_iff_ne]
            omega
          simp only [hL, ckaEagerBImpl, ckaCustomImpl, ckaEagerBChallH, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hne, Bool.or_true,
            ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact hu⟩
      · exact Or.inl fun aSc =>
          let ⟨heq, hpres⟩ :=
            hOther t (fun P h => hS ⟨P, h⟩) (fun P h => hC ⟨P, h⟩) aSc s; ⟨heq, fun z hz => (hpres z hz).trans hu⟩

private def isHiddenDhParty (tStar : ℕ) (epoch : Party → ℕ) (P : Party) : Bool :=
  (P == (Party.senderOf tStar).other && epoch P == tStar - 1) ||
  (P == Party.senderOf tStar && epoch P == tStar)

private theorem not_isHiddenDhParty_of_canSend {State Msg : Type} {s : GameState State Msg}
    {tStar : ℕ} (ht : 1 ≤ tStar) {P : Party} (hcs : s.canSend P = true) :
    isHiddenDhParty tStar s.epoch P = false := by
  have hsends : P.sendsIn (s.epoch P + 1) = true := ((by simpa [GameState.canSend] using hcs : _ ∧ _)).2
  have hS : (Party.senderOf tStar).sendsIn tStar = true := (party_sendsIn_iff_eq_senderOf _ _).mpr rfl
  have hR : (Party.senderOf tStar).other.sendsIn tStar = false := by
    rw [party_other_sendsIn, hS]
    rfl
  have hSsucc : (Party.senderOf tStar).sendsIn (tStar + 1) = false := by
    rw [party_sendsIn_succ, hS]
    rfl
  unfold isHiddenDhParty
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨?_, ?_⟩
  · by_cases hP : P = (Party.senderOf tStar).other
    · right
      intro he
      have : s.epoch P + 1 = tStar := by omega
      rw [this, hP] at hsends
      exact absurd hsends (by rw [hR]; decide)
    · exact Or.inl hP
  · by_cases hP : P = Party.senderOf tStar
    · right
      intro he
      rw [he, hP] at hsends
      exact absurd hsends (by rw [hSsucc]; decide)
    · exact Or.inl hP

private theorem not_isHiddenDhParty_of_corr {State Msg : Type} {s : GameState State Msg}
    {tStar : ℕ} (ht : 1 ≤ tStar) {P : Party}
    (hc : (s.allowCorr tStar || s.finished 1 tStar P) = true) :
    isHiddenDhParty tStar s.epoch P = false := by
  simp only [Bool.or_eq_true, GameState.allowCorr, GameState.finished, decide_eq_true_eq] at hc
  have hleP : s.epoch P ≤ max (s.epoch .A) (s.epoch .B) := by cases P <;> simp
  unfold isHiddenDhParty
  simp [show s.epoch P ≠ tStar - 1 by omega, show s.epoch P ≠ tStar by omega]

private theorem not_isHiddenDhParty_afterReceive {epoch : Party → ℕ}
    (hPP : PingPongInv epoch) {tStar : ℕ} (ht : 1 ≤ tStar) {P : Party}
    (hcr : (epoch P.other == epoch P + 1) = true) :
    isHiddenDhParty tStar (Function.update epoch P (epoch P + 1)) P = false := by
  have hns := not_sendsIn_of_canReceive hPP hcr
  unfold isHiddenDhParty
  simp only [Function.update_self, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨?_, ?_⟩
  · by_cases hP : P = (Party.senderOf tStar).other
    · right
      intro he
      have hR := senderOf_other_sendsIn_pred (tStar := tStar) (by omega)
      rw [he, hP] at hns
      exact absurd hns (by rw [hR]; decide)
    · exact Or.inl hP
  · by_cases hP : P = Party.senderOf tStar
    · right
      intro he
      have hS : (Party.senderOf tStar).sendsIn tStar = true := (party_sendsIn_iff_eq_senderOf _ _).mpr rfl
      rw [he, hP] at hns
      exact absurd hns (by rw [hS]; decide)
    · exact Or.inl hP

private structure DhRedRel (D : DHFun Sc Pt) (tStar : ℕ) (aSc bSc : Sc)
    (p₁ : GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc)
    (s₂ : GameState (HybridState Sc Pt) (HybridMsg Pt)) : Prop where
  pp : PingPongInv s₂.epoch
  role : RoleInv s₂.st s₂.epoch
  epochEq : p₁.1.epoch = s₂.epoch
  lastMsgEq : p₁.1.lastMsg = s₂.lastMsg
  bEq1 : p₁.1.b = false
  bEq2 : s₂.b = false
  kemEq : ∀ P, (p₁.1.st P).2 = (s₂.st P).2
  dhEqOfNotHid : ∀ P, isHiddenDhParty tStar s₂.epoch P = false → (p₁.1.st P).1 = (s₂.st P).1
  preAPubAtRecv : 2 ≤ tStar →
    s₂.epoch (Party.senderOf tStar).other = tStar - 2 →
    s₂.epoch (Party.senderOf tStar) = tStar - 2 →
    (s₂.st (Party.senderOf tStar).other).1 = .pub (D.dh p₁.2 D.base)
  preAPubInTransit : 3 ≤ tStar →
    s₂.epoch (Party.senderOf tStar) = tStar - 2 →
    s₂.epoch (Party.senderOf tStar).other = tStar - 3 →
    ∃ T, s₂.lastMsg = some T ∧ T.1 = D.dh p₁.2 D.base
  aPubInTransit : 2 ≤ tStar →
    s₂.epoch (Party.senderOf tStar).other = tStar - 1 →
    s₂.epoch (Party.senderOf tStar) = tStar - 2 →
    ∃ T, s₂.lastMsg = some T ∧ T.1 = D.dh aSc D.base
  aPubAtSender : s₂.epoch (Party.senderOf tStar) = tStar - 1 →
    (s₂.st (Party.senderOf tStar)).1 = .pub (D.dh aSc D.base)

omit [Zero Pt] [SampleableType Sc] in
private theorem dhRedRel_st_eq_of_not_hid {D : DHFun Sc Pt} {tStar : ℕ} {aSc bSc : Sc}
    {p₁ : GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc}
    {s₂ : GameState (HybridState Sc Pt) (HybridMsg Pt)}
    (hR : DhRedRel D tStar aSc bSc p₁ s₂) {P : Party}
    (hnot : isHiddenDhParty tStar s₂.epoch P = false) :
    p₁.1.st P = s₂.st P :=
  Prod.ext (hR.dhEqOfNotHid P hnot) (hR.kemEq P)

omit [SampleableType Sc] in
/-- Shared `DhRedRel` preservation for honest `send` (not at `tStar - 1` or `tStar`) and `sendAdv`. -/
private theorem dhRedRel_afterSend_honest {D : DHFun Sc Pt} {K : MlKem}
    {kdf : Pt → MlKemSS → CKey} {tStar : ℕ} {aSc bSc : Sc}
    {s₁ s₂ : GameState (HybridState Sc Pt) (HybridMsg Pt)} {lastX : Sc}
    (hR : DhRedRel D tStar aSc bSc (s₁, lastX) s₂) {P : Party}
    (hcs : s₂.canSend P = true) (r : HybridCoins Sc)
    (hnePred : s₂.epoch P + 1 ≠ tStar - 1) :
    let out := (hybridCkaScheme D K kdf).send (s₂.st P) r
    DhRedRel D tStar aSc bSc (s₁.afterSend P out.1 out.2.1, r.1) (s₂.afterSend P out.1 out.2.1) := by
  dsimp only
  have hepEq : s₁.epoch = s₂.epoch := hR.epochEq
  have hkemEq : ∀ Q, (s₁.st Q).2 = (s₂.st Q).2 := hR.kemEq
  have hS_ne_R : Party.senderOf tStar ≠ (Party.senderOf tStar).other := by cases Party.senderOf tStar <;> decide
  have hcsEq : s₂.epoch P = s₂.epoch P.other := ((by simpa [GameState.canSend] using hcs : _ ∧ _)).1
  refine ⟨pingPongInv_afterSend hR.pp hcs, roleInv_afterSend D K kdf hR.role hcs _,
    by simp [GameState.afterSend, hepEq], by simp [GameState.afterSend],
    hR.bEq1, hR.bEq2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    by_cases hQP : Q = P
    · subst hQP
      simp [GameState.afterSend]
    · simp [GameState.afterSend, Function.update_of_ne hQP, hkemEq Q]
  · intro Q hnotQ
    by_cases hQP : Q = P
    · subst hQP
      simp [GameState.afterSend]
    · simp only [GameState.afterSend, Function.update_of_ne hQP] at hnotQ ⊢
      exact hR.dhEqOfNotHid Q (by simpa [isHiddenDhParty, Function.update_of_ne hQP] using hnotQ)
  · intro _ heR' heS'
    by_cases hPR : P = (Party.senderOf tStar).other
    · subst hPR
      simp only [GameState.afterSend, Function.update_self, Function.update_of_ne hS_ne_R] at heR' heS'
      simp only [Party.other_other] at hcsEq
      omega
    · have hPS : P = Party.senderOf tStar := by simpa using party_eq_other_of_ne hPR
      subst hPS
      simp only [GameState.afterSend, Function.update_self, Function.update_of_ne (Ne.symm hS_ne_R)] at heR' heS'
      omega
  · intro _ heS' heR'
    by_cases hPS : P = Party.senderOf tStar
    · subst hPS
      refine ⟨_, rfl, ?_⟩
      cases hst1 : (s₂.st (Party.senderOf tStar)).1 <;> simp [hybridCkaScheme, dhScheme, hst1]
    · have hPR := party_eq_other_of_ne hPS
      subst hPR
      simp only [GameState.afterSend, Function.update_self, Function.update_of_ne hS_ne_R] at heS' heR'
      simp only [Party.other_other] at hcsEq
      omega
  · intro _ heR' heS'
    by_cases hPR : P = (Party.senderOf tStar).other
    · subst hPR
      simp [GameState.afterSend] at heR'
      exact absurd heR' hnePred
    · have hPS : P = Party.senderOf tStar := by simpa using party_eq_other_of_ne hPR
      subst hPS
      simp only [GameState.afterSend, Function.update_self, Function.update_of_ne (Ne.symm hS_ne_R)] at heR' heS'
      omega
  · intro heS'
    by_cases hPS : P = Party.senderOf tStar
    · subst hPS
      simp [GameState.afterSend] at heS'
      exact absurd heS' hnePred
    · simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hPS)] at heS' ⊢
      exact hR.aPubAtSender heS'

private theorem redDhDdh_eq_eagerAB (D : DHFun Sc Pt) (hD : D.Commutes) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
    (aSc bSc : Sc) (Z : Pt) (challKey : Pt → MlKemSS → ProbComp CKey)
    (hck : ∀ ss, challKey (D.dh bSc (D.dh aSc D.base)) ss = pure (kdf Z ss)) :
    redDhDdh D K kdf tStar A (D.dh aSc D.base) (D.dh bSc D.base) Z =ᵈ
      (do let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
          let initK ← if tStar == 1 then pure (aSc, s₀) else do let x₀ ← ($ᵗ Sc : ProbComp Sc); pure (x₀, s₀)
          (simulateQ (ckaEagerABImpl D K kdf tStar challKey aSc bSc) A).run'
            (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false)) := by
  have hne0 : (tStar == 0) = false := by
    simp
    omega
  unfold redDhDdh
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  have hS_ne_R : Party.senderOf tStar ≠ (Party.senderOf tStar).other := by cases Party.senderOf tStar <;> decide
  refine (EvalDistEq.bind_right _ fun xDummy => ?_).trans (evalDistEq_bind_const_sample _)
  refine EvalDistEq.bind_right _ fun s₀ => ?_
  have hcouple : ∀ (x₀ : Sc),
      let initPair : GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc :=
        if tStar == 1 then
          let kp₀ :=
            mlkemKeyGen K s₀;
              ({ b := false, st :=
                fun P => match P with | .A => (.pub (D.dh aSc D.base), .ek kp₀.1)
                                      | .B => (.exp xDummy, .dk kp₀.2) }, xDummy)
        else (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) (x₀, s₀) false, x₀)
      let initK := if tStar == 1 then (aSc, s₀) else (x₀, s₀)
      (simulateQ (redDhDdhImpl D K kdf tStar xDummy (D.dh aSc D.base) (D.dh bSc D.base) Z) A).run' initPair =ᵈ
      (simulateQ (ckaEagerABImpl D K kdf tStar challKey aSc bSc) A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false) := fun x₀ => by
    intro initPair initK
    have hinitRel :
      DhRedRel D tStar aSc bSc initPair (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false) :=
      ⟨pingPongInv_init, roleInv_init D K kdf _,
        by by_cases h1 : tStar == 1 <;> simp [initPair, h1, CryptoGames.CKA.initState],
        by by_cases h1 : tStar == 1 <;> simp [initPair, h1, CryptoGames.CKA.initState],
        by by_cases h1 : tStar == 1 <;> simp [initPair, h1, CryptoGames.CKA.initState], rfl,
        fun P => by by_cases h1 :
                     tStar == 1 <;> [cases P <;> simp [initPair, initK, h1, CryptoGames.CKA.initState,
                       hybridCkaScheme]; simp [initPair, initK, h1]],
        fun P hnot => by
          by_cases h1 : tStar == 1
          · have ht1 : tStar = 1 := by simpa using h1
            subst ht1
            cases P <;> simp [initPair, initK, CryptoGames.CKA.initState, hybridCkaScheme, dhScheme,
              isHiddenDhParty, Party.senderOf] at hnot ⊢
          · simp [initPair, initK, h1],
        fun ht2 heR _ => by
          have h2 : tStar = 2 := by
            simp [CryptoGames.CKA.initState] at heR
            omega
          subst h2
          simp [initPair, initK, CryptoGames.CKA.initState, Party.senderOf, hybridCkaScheme, dhScheme],
        fun _ heS _ => by simp [CryptoGames.CKA.initState] at heS; omega,
        fun _ heR _ => by simp [CryptoGames.CKA.initState] at heR; omega,
        fun heS => by
          have h1 : tStar = 1 := by
            simp [CryptoGames.CKA.initState] at heS
            omega
          subst h1; simp [initK, CryptoGames.CKA.initState, Party.senderOf, hybridCkaScheme, dhScheme]⟩
    refine evalDistEq_simulateQ_run'_of_rel _ _ (DhRedRel D tStar aSc bSc)
      (fun t ⟨s₁, lastX⟩ s₂ hR k₁ k₂ hk => ?_) A hinitRel
    have hepEq : s₁.epoch = s₂.epoch := hR.epochEq
    have hlmEq : s₁.lastMsg = s₂.lastMsg := hR.lastMsgEq
    have hkemEq : ∀ P, (s₁.st P).2 = (s₂.st P).2 := hR.kemEq
    have hcanSendEq : ∀ P, s₁.canSend P = s₂.canSend P := fun P => by simp [GameState.canSend, hepEq]
    have hcanRecvEq : ∀ P, s₁.canReceive P = s₂.canReceive P := fun P => by simp [GameState.canReceive, hepEq]
    have hallowEq : s₁.allowCorr tStar = s₂.allowCorr tStar := by simp [GameState.allowCorr, hepEq]
    have hfinEq : ∀ P, s₁.finished 1 tStar P = s₂.finished 1 tStar P := fun P => by simp [GameState.finished, hepEq]
    rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · simp only [redDhDdhImpl, ckaEagerABImpl, ckaCustomImpl, QueryImpl.add_apply_inl]
      change ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, (s₁, lastX))) >>= (fun z => k₁ z.1 z.2) =ᵈ
        ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s₂)) >>= (fun z => k₂ z.1 z.2)
      simp only [bind_assoc, pure_bind]
      exact EvalDistEq.bind_right _ fun a => hk a (s₁, lastX) s₂ hR
    · simp only [redDhDdhImpl, ckaEagerABImpl, ckaCustomImpl, ckaEagerASendH, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hcanSendEq, hepEq]
      cases h1 : (!(s₂.canSend P) || s₂.epoch P + 1 == tStar)
      · have hcs := canSend_of_or_false h1
        have hcsAnd : s₂.epoch P = s₂.epoch P.other ∧ P.sendsIn (s₂.epoch P + 1) = true := by
          simpa [GameState.canSend] using hcs
        have hstEq : s₁.st P = s₂.st P := dhRedRel_st_eq_of_not_hid hR (not_isHiddenDhParty_of_canSend ht hcs)
        by_cases h2 : (decide (2 ≤ tStar) && (s₂.epoch P + 1 == tStar - 1)) = true
        · have ht2 : 2 ≤ tStar := by
            simp at h2
            exact h2.1
          have heq : s₂.epoch P + 1 = tStar - 1 := by
            simp at h2
            exact h2.2
          have hPR : P = (Party.senderOf tStar).other := eq_senderOf_other_of_sendsIn_pred ht2 (heq ▸ hcsAnd.2)
          have heS : s₂.epoch (Party.senderOf tStar) = tStar - 2 := by
            have h1' := hcsAnd.1
            rw [hPR, Party.other_other] at h1'
            rw [hPR] at heq
            omega
          have hdhPre : (s₂.st P).1 = .pub (D.dh lastX D.base) := by
            rw [hPR]
            exact hR.preAPubAtRecv ht2 (by rw [← hPR]; omega) heS
          simp only [Bool.false_eq_true, ↓reduceIte, h2, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
          refine EvalDistEq.bind_right _ fun seed => EvalDistEq.bind_right _ fun m => ?_
          have hRel' : DhRedRel D tStar aSc bSc
              (s₁.afterSend P (.exp xDummy, .dk (mlkemKeyGen K seed).2)
                  (D.dh aSc D.base, (mlkemKeyGen K seed).1,
                    (match (s₁.st P).2 with
                       | .ek pk => mlkemEncapsTotal K pk m | .dk _ => (defaultMlKemCt, defaultMlKemSS)).1),
                lastX)
              (s₂.afterSend P ((hybridCkaScheme D K kdf).send (s₂.st P) (aSc, (seed, m))).1
                ((hybridCkaScheme D K kdf).send (s₂.st P) (aSc, (seed, m))).2.1) :=
            ⟨pingPongInv_afterSend hR.pp hcs, roleInv_afterSend D K kdf hR.role hcs _,
              by simp [GameState.afterSend, hepEq],
              by rw [hstEq]; cases hst1 : (s₂.st P).1 <;> cases hst2 : (s₂.st P).2 <;> simp [GameState.afterSend,
                             hybridCkaScheme, dhScheme, hst1, hst2],
              hR.bEq1, hR.bEq2,
              fun Q => by
                by_cases hQP : Q = P
                · subst hQP
                  simp [GameState.afterSend, hybridCkaScheme]
                · simp [GameState.afterSend, Function.update_of_ne hQP, hkemEq Q],
              fun Q hnotQ => by
                by_cases hQP : Q = P
                · subst hQP
                  exact absurd hnotQ (by simp [GameState.afterSend, isHiddenDhParty, ← hPR, heq])
                · simp only [GameState.afterSend, Function.update_of_ne hQP] at hnotQ ⊢
                  exact hR.dhEqOfNotHid Q (by simpa [isHiddenDhParty, Function.update_of_ne hQP] using hnotQ),
              fun _ heR' _ => by rw [← hPR] at heR'; simp [GameState.afterSend] at heR'; omega,
              fun _ _ heR' => by rw [← hPR] at heR'; simp [GameState.afterSend] at heR'; omega,
              fun _ _ _ => ⟨_, rfl, by cases hst1 : (s₂.st P).1 <;> simp [hybridCkaScheme, dhScheme, hst1]⟩,
              fun heS' => by simp only [GameState.afterSend,
                              Function.update_of_ne (Ne.symm (hPR ▸ hS_ne_R.symm))] at heS'; omega⟩
          cases hst2 : (s₂.st P).2 <;> simpa only [hstEq, hdhPre, hst2, hybridCkaScheme, dhScheme,
            hD lastX aSc] using hk _ _ _ hRel'
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, hstEq]
          exact EvalDistEq.bind_right _ fun r =>
            hk _ _ _ (dhRedRel_afterSend_honest hR hcs r (by intro heq; simp [show 2 ≤ tStar by omega, heq] at h2))
      · simp only [↓reduceIte, StateT.run_pure, pure_bind]
        exact hk none (s₁, lastX) s₂ hR
    · simp only [redDhDdhImpl, ckaEagerABImpl, ckaCustomImpl, CryptoGames.CKA.sendWithAdversaryCoinsImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind,
        hcanSendEq, hepEq]
      cases h1 : (!(s₂.canSend P) || !decide (s₂.epoch P + 1 + 2 ≤ tStar))
      · have hcs := canSend_of_or_false h1; have hle : s₂.epoch P + 1 + 2 ≤ tStar := by
          by_contra h
          simp [h] at h1
        have hstEq : s₁.st P = s₂.st P := dhRedRel_st_eq_of_not_hid hR (not_isHiddenDhParty_of_canSend ht hcs)
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, hstEq]
        exact hk _ _ _ (dhRedRel_afterSend_honest hR hcs r (by omega))
      · simp only [↓reduceIte, StateT.run_pure, pure_bind]
        exact hk none (s₁, lastX) s₂ hR
    · simp only [redDhDdhImpl, ckaEagerABImpl, ckaCustomImpl, ckaEagerBChallH, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hcanSendEq, hepEq]
      cases h1 : (!(s₂.canSend P) || s₂.epoch P + 1 != tStar)
      · have hcs := canSend_of_or_false h1
        have heq := eq_of_not_canSend_or_bne_false h1
        have hPS : P = Party.senderOf tStar :=
          (party_sendsIn_iff_eq_senderOf P tStar).mp (heq ▸ ((by simpa [GameState.canSend] using hcs : _ ∧ _)).2)
        have hApub : (s₂.st P).1 = .pub (D.dh aSc D.base) := hPS ▸ hR.aPubAtSender (by rw [← hPS]; omega)
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, hkemEq P, hApub, dhScheme, hck]
        refine EvalDistEq.bind_right _ fun seed => EvalDistEq.bind_right _ fun m => hk _ _ _ ?_
        have hrole := by
          simpa [hybridCkaScheme, dhScheme, hApub] using roleInv_afterSend D K kdf hR.role hcs (bSc, (seed, m))
        exact ⟨pingPongInv_afterSend hR.pp hcs, hrole,
          by simp [GameState.afterSend, hepEq], by simp [GameState.afterSend], hR.bEq1, hR.bEq2,
          fun Q => by
            by_cases hQP : Q = P
            · subst hQP
              simp [GameState.afterSend]
            · simp [GameState.afterSend, Function.update_of_ne hQP, hkemEq Q],
          fun Q hnotQ => by
            by_cases hQP : Q = P
            · subst hQP
              exact absurd hnotQ (by simp [GameState.afterSend, isHiddenDhParty, ← hPS, heq])
            · simp only [GameState.afterSend, Function.update_of_ne hQP] at hnotQ ⊢
              exact hR.dhEqOfNotHid Q (by simpa [isHiddenDhParty, Function.update_of_ne hQP] using hnotQ),
          fun _ _ heS' => by rw [← hPS] at heS'; simp [GameState.afterSend] at heS'; omega,
          fun _ heS' _ => by rw [← hPS] at heS'; simp [GameState.afterSend] at heS'; omega,
          fun _ _ heS' => by rw [← hPS] at heS'; simp [GameState.afterSend] at heS'; omega,
          fun heS' => by rw [← hPS] at heS'; simp [GameState.afterSend] at heS'; omega⟩
      · simp only [↓reduceIte, StateT.run_pure, pure_bind]
        exact hk none (s₁, lastX) s₂ hR
    · simp only [redDhDdhImpl, ckaEagerABImpl, ckaCustomImpl, CryptoGames.CKA.receiveImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind,
        hcanRecvEq, hlmEq]
      cases hcr : s₂.canReceive P
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
        exact hk none (s₁, lastX) s₂ hR
      cases hm : s₂.lastMsg
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
        exact hk none (s₁, lastX) s₂ hR
      · rename_i T
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind]
        have hcrEq : s₂.epoch P.other = s₂.epoch P + 1 := by simpa [GameState.canReceive] using hcr
        have hnotHid' := not_isHiddenDhParty_afterReceive hR.pp ht hcr
        refine hk (some ()) _ _ ⟨pingPongInv_afterReceive hR.pp hcr, roleInv_afterReceive D K kdf hR.pp hR.role hcr T,
          by simp [GameState.afterReceive, hepEq], by simp [GameState.afterReceive, hlmEq], hR.bEq1, hR.bEq2,
          fun Q => by
            by_cases hQP : Q = P
            · subst hQP
              simp [GameState.afterReceive, hybridCkaScheme]
            · simp [GameState.afterReceive, Function.update_of_ne hQP, hkemEq Q],
          fun Q hnotQ => by
            by_cases hQP : Q = P
            · subst hQP
              simp only [GameState.afterReceive, Function.update_self, hybridCkaScheme, dhScheme]
              cases (s₁.st Q).1 <;> cases (s₂.st Q).1 <;> rfl
            · simp only [GameState.afterReceive, Function.update_of_ne hQP] at hnotQ ⊢
              exact hR.dhEqOfNotHid Q (by simpa [isHiddenDhParty, Function.update_of_ne hQP] using hnotQ),
          ?_, ?_, ?_, ?_⟩
        · intro ht2 heR' heS'
          by_cases hPR : P = (Party.senderOf tStar).other
          · subst hPR
            simp only [GameState.afterReceive, Function.update_self, Function.update_of_ne hS_ne_R] at heR' heS' ⊢
            obtain ⟨T', hT', hdh'⟩ :=
              hR.preAPubInTransit (by omega) heS' (by omega); rw [hm] at hT'; have hTeq := Option.some.inj hT'.symm
            simp only [hybridCkaScheme, dhScheme]
            cases (s₂.st (Party.senderOf tStar).other).1 <;> simp [← hTeq, hdh']
          · have hPS : P = Party.senderOf tStar := by simpa using party_eq_other_of_ne hPR
            subst hPS
            simp only [GameState.afterReceive, Function.update_self,
              Function.update_of_ne (Ne.symm hS_ne_R)] at heR' heS'
            have hns := not_sendsIn_of_canReceive hR.pp hcr
            rw [heS'] at hns
            exact absurd hns (by rw [senderOf_sendsIn_pred2 (by omega)]; decide)
        · intro _ heS' heR'
          by_cases hPR : P = (Party.senderOf tStar).other
          · subst hPR
            simp only [GameState.afterReceive, Function.update_self, Function.update_of_ne hS_ne_R] at heR' heS'
            simp only [Party.other_other] at hcrEq
            omega
          · have hPS : P = Party.senderOf tStar := by simpa using party_eq_other_of_ne hPR
            subst hPS
            simp only [GameState.afterReceive, Function.update_self,
              Function.update_of_ne (Ne.symm hS_ne_R)] at heS' heR'
            omega
        · intro _ heR' heS'
          by_cases hPR : P = (Party.senderOf tStar).other
          · subst hPR
            simp only [GameState.afterReceive, Function.update_self] at heR'
            simp only [isHiddenDhParty, Function.update_self, heR', beq_self_eq_true, Bool.and_true,
              Bool.true_or] at hnotHid'
            exact absurd hnotHid' (by decide)
          · have hPS : P = Party.senderOf tStar := by simpa using party_eq_other_of_ne hPR
            subst hPS
            simp only [GameState.afterReceive, Function.update_self,
              Function.update_of_ne (Ne.symm hS_ne_R)] at heR' heS'
            omega
        · intro heS'
          by_cases hPS : P = Party.senderOf tStar
          · subst hPS
            simp only [GameState.afterReceive, Function.update_self] at heS' ⊢
            obtain ⟨T', hT', hdh'⟩ :=
              hR.aPubInTransit (by omega) (by omega) (by omega); rw [hm] at hT'; have hTeq := Option.some.inj hT'.symm
            simp only [hybridCkaScheme, dhScheme]
            cases (s₂.st (Party.senderOf tStar)).1 <;> simp [← hTeq, hdh']
          · simp only [GameState.afterReceive, Function.update_of_ne (Ne.symm hPS)] at heS' ⊢
            exact hR.aPubAtSender heS'
    · simp only [redDhDdhImpl, ckaEagerABImpl, ckaCustomImpl, CryptoGames.CKA.corrImpl,
        QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind, hallowEq, hfinEq]
      by_cases h1 : (s₂.allowCorr tStar || s₂.finished 1 tStar P) = true
      · have hstC : s₁.st P = s₂.st P := dhRedRel_st_eq_of_not_hid hR (not_isHiddenDhParty_of_corr ht h1)
        simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, hstC]
        exact hk (some (s₂.st P)) (s₁, lastX) s₂ hR
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
        exact hk none (s₁, lastX) s₂ hR
  by_cases h1 : tStar == 1
  · simp only [h1, ↓reduceIte, pure_bind]
    simpa only [h1, ↓reduceIte] using hcouple xDummy
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact EvalDistEq.bind_right _ fun x₀ =>
      by simpa only [h1, Bool.false_eq_true, ↓reduceIte] using hcouple x₀

private theorem ckaEagerAB_branch_eq_lazy (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (challKey : Pt → MlKemSS → ProbComp CKey)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    (do let aSc ← ($ᵗ Sc : ProbComp Sc); let bSc ← ($ᵗ Sc : ProbComp Sc); let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
        let initK ← if tStar == 1 then pure (aSc, s₀) else do let x₀ ← ($ᵗ Sc : ProbComp Sc); pure (x₀, s₀)
        (simulateQ (ckaEagerABImpl D K kdf tStar challKey aSc bSc) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false)) =ᵈ
      ckaLazyCustomBranch D K kdf tStar challKey A := by
  unfold ckaLazyCustomBranch
  by_cases h1 : tStar = 1
  · subst h1
    have hEqImpl : ∀ aS bS, ckaEagerABImpl D K kdf 1 challKey aS bS = ckaEagerBImpl D K kdf 1 challKey bS :=
      fun aS bS => by
      apply QueryImpl.ext; intro t; rcases t with _ | ((((P | _) | _) | _) | _) <;> rfl
    simp only [beq_self_eq_true, ↓reduceIte, pure_bind, hEqImpl]
    refine EvalDistEq.trans ?_ ((evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed)).bind_left _).symm
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.bind_right _ fun aSc =>
      (evalDistEq_bind_swap _ _ _).trans
        (EvalDistEq.bind_right _ fun s₀ => ckaEagerB_eq_lazy D K kdf 1 le_rfl challKey A (aSc, s₀))
  · have ht2 : 2 ≤ tStar := by omega
    simp only [show (tStar == 1) = false by simp [h1], Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine EvalDistEq.trans ?_ ((evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed)).bind_left _).symm
    simp only [bind_assoc, pure_bind]
    refine (EvalDistEq.bind_right _ fun _ => evalDistEq_bind_swap _ _ _).trans ((evalDistEq_bind_swap _ _ _).trans
      ((EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ => evalDistEq_bind_swap _ _ _).trans
        ((EvalDistEq.bind_right _ fun _ => evalDistEq_bind_swap _ _ _).trans ((evalDistEq_bind_swap _ _ _).trans
          (EvalDistEq.bind_right _ fun x₀ => EvalDistEq.bind_right _ fun s₀ => (evalDistEq_bind_swap _ _ _).trans
            ((EvalDistEq.bind_right _ fun bSc => ckaEagerAB_eq_eagerB D K kdf tStar ht2 challKey A (x₀, s₀) bSc).trans
              (ckaEagerB_eq_lazy D K kdf tStar ht challKey A (x₀, s₀))))))))

private theorem classical_hop1_ddh [SampleableType Pt] (D : DHFun Sc Pt) (hD : D.Commutes)
    (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    𝒟[ckaLazyCustomBranch D K kdf tStar
        (fun _ ss => do let Z ← ($ᵗ Pt : ProbComp Pt); pure (kdf Z ss)) A].boolDist
      𝒟[ckaLazyCustomBranch D K kdf tStar (fun dh ss => pure (kdf dh ss)) A] =
      dhDdhAdvantage D (redDhDdh D K kdf tStar A) := by
  rw [dhDdhAdvantage_eq_boolDist]
  have hFalse : dhDdhBranch D false (redDhDdh D K kdf tStar A) =ᵈ
      ckaLazyCustomBranch D K kdf tStar (fun dh ss => pure (kdf dh ss)) A := by
    unfold dhDdhBranch
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact (EvalDistEq.bind_right _ fun aSc => EvalDistEq.bind_right _ fun bSc =>
      redDhDdh_eq_eagerAB D hD K kdf tStar ht A aSc bSc (D.dh bSc (D.dh aSc D.base))
        (fun dh ss => pure (kdf dh ss)) (fun _ => rfl)).trans
      (ckaEagerAB_branch_eq_lazy D K kdf tStar ht _ A)
  have hTrue : dhDdhBranch D true (redDhDdh D K kdf tStar A) =ᵈ
      ckaLazyCustomBranch D K kdf tStar
        (fun _ ss => do let Z ← ($ᵗ Pt : ProbComp Pt); pure (kdf Z ss)) A := by
    unfold dhDdhBranch
    simp only [↓reduceIte]
    refine (EvalDistEq.bind_right _ fun aSc => EvalDistEq.bind_right _ fun bSc =>
      EvalDistEq.bind_right _ fun Z =>
        redDhDdh_eq_eagerAB D hD K kdf tStar ht A aSc bSc Z (fun _ ss => pure (kdf Z ss))
          (fun _ => rfl)).trans ?_
    refine (EvalDistEq.bind_right _ fun _ => evalDistEq_bind_swap _ _ _).trans ?_
    refine (evalDistEq_bind_swap _ _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun Z =>
      ckaEagerAB_branch_eq_lazy D K kdf tStar ht (fun _ ss => pure (kdf Z ss)) A).trans ?_
    unfold ckaLazyCustomBranch
    exact (evalDistEq_bind_swap _ _ _).trans
      (EvalDistEq.bind_right _ fun k => ckaEagerZ_eq_lazy D K kdf tStar ht A k)
  rw [hTrue.evalDist_eq, hFalse.evalDist_eq]

/-- Unified PRF simulation lemma for `redClassicalKdfPrf` (covers both `b = true` and `b = false`). -/
private theorem redClassicalKdfPrf_sim_eq [SampleableType CKey] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (b : Bool) (key : Pt) (k : HybridKey Sc)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    let prfOuter :
      QueryImpl (unifSpec + MACScheme.prfSpec MlKemSS CKey) (StateT (MACScheme.PRFState Pt MlKemSS CKey) ProbComp) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (MACScheme.PRFState Pt MlKemSS CKey) ProbComp) +
        MACScheme.prfEval (classicalKdfPrf kdf)
    (simulateQ prfOuter
      ((simulateQ (redClassicalKdfPrfImpl D K kdf tStar) A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false))).run' { key, b } =ᵈ
    (simulateQ
      (ckaLazyCustomImpl D K kdf tStar
        (if b then fun _ _ => ($ᵗ CKey : ProbComp CKey) else fun _ ss =>
          pure (kdf key ss))) A).run' (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false) := by
  intro prfOuter
  rw [simulateQ_run'_flatten]
  let Inv : GameState (HybridState Sc Pt) (HybridMsg Pt) × MACScheme.PRFState Pt MlKemSS CKey → Prop :=
    fun p => p.2.b = b ∧ (b = false → p.2.key = key) ∧ (b = true → usedCkaEpochGe tStar p.1 = false → p.2.table = [])
  refine evalDistEq_simulateQ_run'_of_map _ _ Inv Prod.fst (fun t ⟨s, q⟩ ⟨hb, hk, htab⟩ => ?_)
    (fun t ⟨s, q⟩ ⟨hb, hk, htab⟩ => ?_) A ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  · dsimp only at hb hk htab; rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P) <;> intro z hz
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
        QueryImpl.add_apply_inl, liftM_stateT_run, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
        prfOuter, StateT.run_bind, StateT.run_pure, map_bind, map_pure, mem_support_bind_iff,
        mem_support_pure_iff] at hz
      rcases hz with ⟨w, hw, rfl⟩; have hw2 :=
                  mem_support_liftTarget_ofLift_run hw; exact
                    ⟨hw2 ▸ hb, fun h => hw2 ▸ hk h, fun h hu => hw2 ▸ htab h hu⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hb, hk, htab⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, prfOuter,
          simulateQ_stateT_liftProbTo, bind_map_left, map_bind, map_pure, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact ⟨hb, hk, fun h hu' => htab h (usedCkaEpochGe_of_afterSend_false hu')⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar)) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set, StateT.run_pure,
          pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz <;> rcases hz with rfl
      · exact ⟨hb, hk, htab⟩
      · exact ⟨hb, hk, fun h hu' => htab h (usedCkaEpochGe_of_afterSend_false hu')⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar)
      · have hcs := canSend_of_or_false h1; have heq := eq_of_not_canSend_or_bne_false h1; have hm :=
          epoch_eq_max_of_canSend hcs
        have hnotU : usedCkaEpochGe tStar s = false := by
          unfold usedCkaEpochGe
          simp
          omega
        cases b
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, MACScheme.evalQuery,
            simulateQ_query_apply, QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, hb,
            map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact ⟨hb, hk, fun h => by simp at h⟩
        · have hnil : q.table = [] := htab rfl hnotU
          simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, MACScheme.evalQuery,
            simulateQ_query_apply, QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, hb, hnil,
            List.lookup_nil, map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, _, _, rfl⟩; exact
                      ⟨rfl, fun h =>
                        by simp at h, fun _ hu' => absurd (usedCkaEpochGe_afterSend_true heq) (by rw [hu']; decide)⟩
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hb, hk, htab⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hcr : s.canReceive P; · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure,
        simulateQ_pure, map_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hb, hk, htab⟩
      cases hm : s.lastMsg <;> simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
        mem_support_pure_iff] at hz <;> rcases hz with rfl
      · exact ⟨hb, hk, htab⟩
      · exact ⟨hb, hk, fun h hu' => htab h (by rwa [usedCkaEpochGe_afterReceive_eq hcr] at hu')⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
        QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split_ifs at hz <;> simp only [StateT.run_pure, simulateQ_pure, map_pure,
        mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact ⟨hb, hk, htab⟩
  · dsimp only at hb hk htab; rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · simp [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl, ckaLazyCustomImpl,
        ckaCustomImpl, prfOuter]
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
        ckaLazyCustomImpl, ckaCustomImpl, CryptoGames.CKA.sendImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
      · simp [h1]
      simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, prfOuter,
        simulateQ_stateT_liftProbTo, bind_map_left, map_bind, map_pure]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
        ckaLazyCustomImpl, ckaCustomImpl, CryptoGames.CKA.sendWithAdversaryCoinsImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs <;> simp
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
        ckaLazyCustomImpl, ckaCustomImpl, ckaLazyChallH, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
      cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar)
      swap
      · simp
      have hcs := canSend_of_or_false h1; have heq := eq_of_not_canSend_or_bne_false h1; have hm :=
        epoch_eq_max_of_canSend hcs
      have hnotU : usedCkaEpochGe tStar s = false := by
        unfold usedCkaEpochGe
        simp
        omega
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, prfOuter,
          simulateQ_stateT_liftProbTo, bind_map_left, MACScheme.evalQuery, simulateQ_query_apply,
          QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, classicalKdfPrf, hk rfl, hb,
          map_bind, map_pure]
        exact EvalDistEq.bind_right _ fun _ => by cases hst : (s.st P).2 <;> simp [hst, hybridCkaScheme]
      · have hnil : q.table = [] := htab rfl hnotU
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, prfOuter,
          simulateQ_stateT_liftProbTo, bind_map_left, MACScheme.evalQuery, simulateQ_query_apply,
          QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, hb, hnil, List.lookup_nil,
          map_bind, map_pure]
        exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
          by cases hst : (s.st P).2 <;> simp [hst, hybridCkaScheme]
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
        ckaLazyCustomImpl, ckaCustomImpl, CryptoGames.CKA.receiveImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
      cases s.canReceive P <;> cases s.lastMsg <;> simp
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
        ckaLazyCustomImpl, ckaCustomImpl, CryptoGames.CKA.corrImpl, QueryImpl.add_apply_inr,
        StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs <;> simp

private theorem classical_hop2_prf [SampleableType Pt] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    𝒟[ckaLazyCustomBranch D K kdf tStar (fun _ _ => ($ᵗ CKey : ProbComp CKey)) A].boolDist
      𝒟[ckaLazyCustomBranch D K kdf tStar
          (fun _ ss => do let Z ← ($ᵗ Pt : ProbComp Pt); pure (kdf Z ss)) A] =
      (classicalKdfPrf kdf).prfAdvantage (redClassicalKdfPrf D K kdf tStar A) := by
  rw [prfAdvantage_eq_boolDist]
  have hne0 : (tStar == 0) = false := by
    simp
    omega
  have hbranch : ∀ b : Bool,
      (classicalKdfPrf kdf).branch b (redClassicalKdfPrf D K kdf tStar A) =ᵈ
        (do let key ← ($ᵗ Pt : ProbComp Pt)
            ckaLazyCustomBranch D K kdf tStar
              (if b then fun _ _ => ($ᵗ CKey : ProbComp CKey) else fun _ ss => pure (kdf key ss)) A) := fun b => by
    unfold MACScheme.branch redClassicalKdfPrf ckaLazyCustomBranch
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind]
    refine EvalDistEq.bind_right _ fun key => ?_
    rw [simulateQ_stateT_liftProbTo]
    simp only [bind_map_left]
    exact EvalDistEq.bind_right _ fun k => redClassicalKdfPrf_sim_eq D K kdf tStar b key k A
  have hTrue : (classicalKdfPrf kdf).branch true (redClassicalKdfPrf D K kdf tStar A) =ᵈ
      ckaLazyCustomBranch D K kdf tStar (fun _ _ => ($ᵗ CKey : ProbComp CKey)) A := by
    have h := hbranch true
    simp only [↓reduceIte] at h
    exact h.trans (evalDistEq_bind_const_sample _)
  have hFalse : (classicalKdfPrf kdf).branch false (redClassicalKdfPrf D K kdf tStar A) =ᵈ
      ckaLazyCustomBranch D K kdf tStar
        (fun _ ss => do let Z ← ($ᵗ Pt : ProbComp Pt); pure (kdf Z ss)) A := by
    have h := hbranch false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    unfold ckaLazyCustomBranch at h ⊢
    exact h.trans ((evalDistEq_bind_swap _ _ _).trans
      (EvalDistEq.bind_right _ fun k => ckaEagerZ_eq_lazy D K kdf tStar ht A k))
  rw [hTrue.evalDist_eq, hFalse.evalDist_eq]

/-- **Classical Branch Theorem (Single-Epoch, All `tStar : ℕ`):**
Requiring ONLY `D.Commutes` (zero assumptions on `K : MlKem`!), standard ACD19 CKA security holds
for `hybridCkaScheme D K kdf` up to `Adv^{ddh}_D + Adv^{prf}_{classicalKdfPrf}`. -/
theorem hybridCkaAdvantage_le_classical [SampleableType Pt] [SampleableType CKey]
    (D : DHFun Sc Pt) (hD : D.Commutes) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    CryptoGames.CKA.advantage (hybridCkaScheme D K kdf) 1 tStar A ≤
      dhDdhAdvantage D (redDhDdh D K kdf tStar A) +
      (classicalKdfPrf kdf).prfAdvantage (redClassicalKdfPrf D K kdf tStar A) := by
  by_cases h0 : tStar = 0
  · subst h0
    rw [ckaAdvantage_zero]
    exact bot_le
  · have ht : 1 ≤ tStar := by omega
    have hT := ckaLazyCustom_eq_ckaBranch D K kdf tStar true A
    simp only [↓reduceIte] at hT
    have hF := ckaLazyCustom_eq_ckaBranch D K kdf tStar false A
    simp only [Bool.false_eq_true, ↓reduceIte] at hF
    rw [ckaAdvantage_eq_boolDist, ← hT.evalDist_eq, ← hF.evalDist_eq]
    have htri := boolDist_triangle
      𝒟[ckaLazyCustomBranch D K kdf tStar (fun _ _ => ($ᵗ CKey : ProbComp CKey)) A]
      𝒟[ckaLazyCustomBranch D K kdf tStar
        (fun _ ss => do let Z ← ($ᵗ Pt : ProbComp Pt); pure (kdf Z ss)) A]
      𝒟[ckaLazyCustomBranch D K kdf tStar (fun dh ss => pure (kdf dh ss)) A]
    rw [classical_hop2_prf D K kdf tStar ht A, classical_hop1_ddh D hD K kdf tStar ht A] at htri
    simpa [add_comm] using htri

/-- **Single-Epoch Hybrid `min` Combinator Theorem:**
Whenever both X25519 DH and SPQR ML-KEM-768 are active on epoch `tStar`, the adversary's
advantage is bounded by `min(classicalDdhBound, pqMlKemBound)` — security holds as long as
*either* classical DDH *or* ML-KEM-768 stays hard! -/
theorem hybridCkaAdvantage_le_min [DecidableEq Pt] [SampleableType Pt] [SampleableType CKey]
    (D : DHFun Sc Pt) (hD : D.Commutes) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (tStar : ℕ)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    CryptoGames.CKA.advantage (hybridCkaScheme D K kdf) 1 tStar A ≤
      min
        (dhDdhAdvantage D (redDhDdh D K kdf tStar A) +
         (classicalKdfPrf kdf).prfAdvantage (redClassicalKdfPrf D K kdf tStar A))
        (mlkemIndCcaAdvantage K (redMlKemCca D K kdf tStar (liftToRevealDh A)) +
         (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf tStar (liftToRevealDh A)) +
         δ_mlkem) :=
  le_min
    (hybridCkaAdvantage_le_classical D hD K kdf tStar A)
    (hybridCkaAdvantage_le_pq D K kdf δ_mlkem hCorr tStar A)

end ClassicalProof

/-! ## 4. Multi-Epoch (`q_ep` Epochs) Hybrid Reductions and `min` Combinator -/

section MultiEpoch

variable {Sc Pt CKey : Type} [Zero Pt] [SampleableType Sc] [SampleableType CKey]

/-- Straight-line reduction from hybrid step `j → j + 1` of `multiEpochRevealDhGame` to
single-epoch `revealDhGame` at challenge epoch `tStar = j + 1`. -/
@[expose] def multiToSingleRevealDhImpl (q_ep j : ℕ) :
    QueryImpl (unifSpec + MultiEpochRevealDhSpec Sc Pt CKey)
      (StateT (Party → ℕ) (OracleComp (unifSpec + RevealDhSpec Sc Pt CKey))) where
  toFun
  | .inl u =>
    StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey) (.inl u) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) _)
  | .inr (.inl (.inl P)) => do
    let ep : Party → ℕ ← get
    let nextEp := ep P + 1
    if decide (q_ep < nextEp) then return none
    if nextEp ≤ j then
      let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
        (.inr (.inl (.inl (.inl (.inl (.inl (.inl P))))))) :
        OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridMsg Pt × CKey)))
      match res with
      | none => return none
      | some (T, _) =>
        set (Function.update ep P nextEp)
        let I' ← StateT.lift (liftProbTo (S := RevealDhSpec Sc Pt CKey) ($ᵗ CKey : ProbComp CKey))
        return some (T, I')
    else if nextEp == j + 1 then
      let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
        (.inr (.inl (.inl (.inl (.inl (.inr P)))))) :
        OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridMsg Pt × CKey)))
      match res with
      | none => return none
      | some pair =>
        set (Function.update ep P nextEp)
        return some pair
    else
      let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
        (.inr (.inl (.inl (.inl (.inl (.inl (.inl P))))))) :
        OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option (HybridMsg Pt × CKey)))
      match res with
      | none => return none
      | some pair =>
        set (Function.update ep P nextEp)
        return some pair
  | .inr (.inl (.inr P)) => do
    let ep : Party → ℕ ← get
    let res ← StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
      (.inr (.inl (.inl (.inl (.inr P))))) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (Option Unit))
    match res with
    | none => return none
    | some () =>
      set (Function.update ep P (ep P + 1))
      return some ()
  | .inr (.inr P) =>
    StateT.lift (query (spec := unifSpec + RevealDhSpec Sc Pt CKey) (.inr (.inl (.inr P))) :
      OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) (CryptoGames.CKA.DDH.State Sc Pt))

/-- Single-epoch broken-DH adversary extracted from `MultiEpochRevealDhAdv` at step `j`. -/
@[expose] def multiToSingleRevealDhRed (q_ep j : ℕ)
    (A : MultiEpochRevealDhAdv Sc Pt CKey) : RevealDhAdversary Sc Pt CKey :=
  (simulateQ (multiToSingleRevealDhImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) q_ep j) A).run'
    (fun _ => 0)

/-- Straight-line reduction from hybrid step `j → j + 1` of `multiEpochHybridGame` (no `revealDh`)
to standard ACD19 single-epoch `CKA` at challenge epoch `tStar = j + 1`. -/
@[expose] def multiToSingleCkaImpl (q_ep j : ℕ) :
    QueryImpl (unifSpec + MultiEpochHybridSpec Pt CKey)
      (StateT (Party → ℕ) (OracleComp (unifSpec +
        CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey))) where
  toFun
  | .inl u =>
    StateT.lift (query (spec := unifSpec +
      CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) (.inl u) :
      OracleComp (unifSpec +
        CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) _)
  | .inr (.inl P) => do
    let ep : Party → ℕ ← get
    let nextEp := ep P + 1
    if decide (q_ep < nextEp) then return none
    if nextEp ≤ j then
      let res ← StateT.lift (query (spec := unifSpec +
        CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
        (.inr (.inl (.inl (.inl (.inl P))))) :
        OracleComp (unifSpec +
          CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
          (Option (HybridMsg Pt × CKey)))
      match res with
      | none => return none
      | some (T, _) =>
        set (Function.update ep P nextEp)
        let I' ← StateT.lift (liftProbTo
          (S := CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
          ($ᵗ CKey : ProbComp CKey))
        return some (T, I')
    else if nextEp == j + 1 then
      let res ← StateT.lift (query (spec := unifSpec +
        CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
        (.inr (.inl (.inl (.inr P)))) :
        OracleComp (unifSpec +
          CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
          (Option (HybridMsg Pt × CKey)))
      match res with
      | none => return none
      | some pair =>
        set (Function.update ep P nextEp)
        return some pair
    else
      let res ← StateT.lift (query (spec := unifSpec +
        CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
        (.inr (.inl (.inl (.inl (.inl P))))) :
        OracleComp (unifSpec +
          CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
          (Option (HybridMsg Pt × CKey)))
      match res with
      | none => return none
      | some pair =>
        set (Function.update ep P nextEp)
        return some pair
  | .inr (.inr P) => do
    let ep : Party → ℕ ← get
    let res ← StateT.lift (query (spec := unifSpec +
      CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
      (.inr (.inl (.inr P))) :
      OracleComp (unifSpec +
        CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
        (Option Unit))
    match res with
    | none => return none
    | some () =>
      set (Function.update ep P (ep P + 1))
      return some ()

/-- Single-epoch passive CKA adversary extracted from `MultiEpochHybridAdv` at step `j`. -/
@[expose] def multiToSingleCkaRed (q_ep j : ℕ) (A : MultiEpochHybridAdv Pt CKey) :
    CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey :=
  (simulateQ (multiToSingleCkaImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) q_ep j) A).run'
    (fun _ => 0)

private theorem revealDhBranch_multiToSingle_eq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (q_ep j : ℕ) (b : Bool) (A : MultiEpochRevealDhAdv Sc Pt CKey) :
    revealDhBranch D K kdf 1 (j + 1) b (multiToSingleRevealDhRed q_ep j A) =ᵈ
      multiEpochRevealDhHybrid D K kdf q_ep (if b then j + 1 else j) A := by
  unfold revealDhBranch multiToSingleRevealDhRed multiEpochRevealDhHybrid
  refine EvalDistEq.bind_right _ fun k => ?_
  let outer : QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey) (StateT (RevealDhState Sc Pt) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RevealDhState Sc Pt) ProbComp) +
      revealDhOracleImpl D K kdf 1 (j + 1)
  change (simulateQ outer ((simulateQ (multiToSingleRevealDhImpl q_ep j) A).run' _)).run' _ =ᵈ _
  rw [simulateQ_run'_flatten]
  let Inv : (Party → ℕ) × RevealDhState Sc Pt → Prop := fun p => p.1 = p.2.base.epoch ∧ p.2.base.b = b
  let φ : (Party → ℕ) × RevealDhState Sc Pt → GameState (HybridState Sc Pt) (HybridMsg Pt) :=
    fun p => { p.2.base with b := false }
  refine evalDistEq_simulateQ_run'_of_map _ _ Inv φ (fun t ⟨ep, s⟩ ⟨hep, hb⟩ => ?_)
    (fun t ⟨ep, s⟩ ⟨hep, hb⟩ => ?_) A ⟨rfl, rfl⟩
  · dsimp only at hep hb; rcases t with u | ((P | P) | P) <;> intro z hz
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
        outer, StateT.run_bind, StateT.run_pure, map_bind, map_pure, mem_support_bind_iff,
        mem_support_pure_iff] at hz
      rcases hz with ⟨w, hw, rfl⟩; have hw2 := mem_support_liftTarget_ofLift_run hw; exact ⟨hw2 ▸ hep, hw2 ▸ hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases hq : decide (q_ep < ep P + 1) = true
      · simp only [hq, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
      · by_cases hle : ep P + 1 ≤ j
        · have hne : (s.base.epoch P + 1 == j + 1) = false := by
            simp only [beq_eq_false_iff_ne]
            rw [← hep]
            omega
          simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, StateT.run_bind, StateT.run_lift,
            simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
            StateT.run_get, pure_bind, hne, Bool.or_false] at hz
          cases hcs : s.base.canSend P <;> simp only [hcs, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            simulateQ_stateT_liftProbTo, bind_map_left, map_bind, map_pure, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          · rcases hz with rfl; exact ⟨hep, hb⟩
          · rcases hz with ⟨_, _, _, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
        · by_cases heq : (ep P + 1 == j + 1) = true
          · have heq' : (s.base.epoch P + 1 != j + 1) = false := by
              rw [← hep]
              simp only [bne_eq_false_iff_eq]
              simpa using heq
            simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, heq, StateT.run_bind, StateT.run_lift,
              simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, revealDhOracleImpl, revealDhChallImpl, StateT.run_get, pure_bind,
              heq', Bool.or_false] at hz
            cases hcs : s.base.canSend P; · simp only [hcs, Bool.not_false, ↓reduceIte, StateT.run_pure,
              pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
            cases hb' : s.base.b <;> simp only [hcs, hb', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              StateT.run_bind, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_pure, map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
            · rcases hz with ⟨_, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
            · rcases hz with ⟨_, _, _, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
          · have hne : (s.base.epoch P + 1 == j + 1) = false := by
              rw [← hep]
              exact Bool.eq_false_iff.mpr heq
            simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, heq, StateT.run_bind, StateT.run_lift,
              simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
              StateT.run_get, pure_bind, hne, Bool.or_false] at hz
            cases hcs : s.base.canSend P <;> simp only [hcs, Bool.not_false, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
              StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure, map_bind, map_pure,
              mem_support_bind_iff, mem_support_pure_iff] at hz
            · rcases hz with rfl; exact ⟨hep, hb⟩
            · rcases hz with ⟨_, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
        revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl] at hz
      cases hcr : s.base.canReceive P; · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure,
        pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
      cases hm : s.base.lastMsg <;> simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
        mem_support_pure_iff] at hz <;> rcases hz with rfl
      · exact ⟨hep, hb⟩
      · exact ⟨by simp [GameState.afterReceive, hep], hb⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind,
        simulateQ_pure, simulateQ_query_apply, outer, revealDhOracleImpl, revealDhExposureImpl,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hep, hb⟩
  · dsimp only at hep hb; rcases t with u | ((P | P) | P)
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
        outer, StateT.run_bind, map_bind, φ]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        multiEpochHybridImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
        StateT.run_get, pure_bind]
      rw [show (φ (ep, s)).canSend P = s.base.canSend P from rfl, show (φ (ep, s)).epoch P = ep P by simp [φ, hep]]
      by_cases hq : decide (q_ep < ep P + 1) = true
      · simp only [hq, ↓reduceIte, Bool.or_true, StateT.run_pure, simulateQ_pure, map_pure, φ]
        exact EvalDistEq.rfl
      by_cases hle : ep P + 1 ≤ j
      · have hne : (s.base.epoch P + 1 == j + 1) = false := by
          simp only [beq_eq_false_iff_ne]
          rw [← hep]
          omega
        have hleIf : ep P + 1 ≤ (if b then j + 1 else j) := by cases b <;> simp <;> omega
        simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, hleIf, Bool.or_false, StateT.run_bind,
          StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
          QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
          CryptoGames.CKA.sendImpl, StateT.run_get, pure_bind, hne]
        cases s.base.canSend P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, StateT.run_bind, StateT.run_lift, liftM_stateT_run, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
          simulateQ_stateT_liftProbTo, bind_map_left, map_bind, map_pure, φ,
            GameState.afterSend] <;> exact EvalDistEq.rfl
      · by_cases heq : (ep P + 1 == j + 1) = true
        · have heqN : ep P + 1 = j + 1 := by simpa using heq
          have heq' : (s.base.epoch P + 1 != j + 1) = false := by
            rw [← hep]
            simp only [bne_eq_false_iff_eq]
            exact heqN
          simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, heq, Bool.or_false, StateT.run_bind,
            StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl, revealDhChallImpl,
            StateT.run_get, pure_bind, heq', hb]
          cases s.base.canSend P
          · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure, φ]
            exact EvalDistEq.rfl
          cases b <;> simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hle,
            show ep P + 1 ≤ j + 1 by omega, StateT.run_bind, liftM_stateT_run, StateT.run_set,
            StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure, map_bind, map_pure, φ,
            GameState.afterSend] <;> exact EvalDistEq.rfl
        · have hne : (s.base.epoch P + 1 == j + 1) = false := by
            rw [← hep]
            exact Bool.eq_false_iff.mpr heq
          have hneN : ep P + 1 ≠ j + 1 := by
            intro h
            simp [h] at heq
          have hnotLe : ¬(ep P + 1 ≤ if b then j + 1 else j) := by cases b <;> simp <;> omega
          simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, heq, hnotLe, Bool.or_false,
            StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
            outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
            CryptoGames.CKA.sendImpl, StateT.run_get, pure_bind, hne]
          cases s.base.canSend P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind,
            bind_assoc, simulateQ_pure, map_bind, map_pure, φ, GameState.afterSend] <;> exact EvalDistEq.rfl
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        multiEpochHybridImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
        StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl]
      rw [show (φ (ep, s)).canReceive P = s.base.canReceive P from rfl,
        show (φ (ep, s)).lastMsg = s.base.lastMsg from rfl]
      cases s.base.canReceive P
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure, φ]
        exact EvalDistEq.rfl
      cases s.base.lastMsg <;> simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure, φ,
          GameState.afterReceive] <;> exact EvalDistEq.rfl
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        multiEpochHybridImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, outer,
        revealDhOracleImpl, revealDhExposureImpl, StateT.run_lift, StateT.run_bind, StateT.run_get,
        StateT.run_pure, pure_bind, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, map_pure, φ]
      exact EvalDistEq.rfl

private theorem ckaBranch_multiToSingle_eq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (q_ep j : ℕ) (b : Bool) (A : MultiEpochHybridAdv Pt CKey) :
    ckaBranch D K kdf (j + 1) b (multiToSingleCkaRed q_ep j A) =ᵈ
      multiEpochRevealDhHybrid D K kdf q_ep (if b then j + 1 else j) (liftMultiToRevealDh A) := by
  have h1 : ckaBranch D K kdf (j + 1) b (multiToSingleCkaRed q_ep j A) =ᵈ
      revealDhBranch D K kdf 1 (j + 1) b (multiToSingleRevealDhRed q_ep j (liftMultiToRevealDh A)) := by
    unfold ckaBranch revealDhBranch multiToSingleCkaRed multiToSingleRevealDhRed liftMultiToRevealDh
    refine EvalDistEq.bind_right _ fun k => ?_
    let S := CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey
    let outerCka : QueryImpl (unifSpec + S) (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) +
          CryptoGames.CKA.oracleImpl (hybridCkaScheme D K kdf) 1 (j + 1)
    let outerRev : QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey) (StateT (RevealDhState Sc Pt) ProbComp) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RevealDhState Sc Pt) ProbComp) +
        revealDhOracleImpl D K kdf 1 (j + 1)
    let liftQ :
      QueryImpl (unifSpec + MultiEpochHybridSpec Pt CKey)
        (OracleComp (unifSpec + MultiEpochRevealDhSpec Sc Pt CKey)) := QueryImpl.mk fun q => match q with
      | .inl u => (query (spec := unifSpec + MultiEpochRevealDhSpec Sc Pt CKey) (.inl u) : OracleComp _ _)
      | .inr c => (query (spec := unifSpec + MultiEpochRevealDhSpec Sc Pt CKey) (.inr (.inl c)) : OracleComp _ _)
    change (simulateQ outerCka ((simulateQ (multiToSingleCkaImpl q_ep j) A).run' _)).run' _ =ᵈ
      (simulateQ outerRev ((simulateQ (multiToSingleRevealDhImpl q_ep j) (simulateQ liftQ A)).run' _)).run' _
    rw [simulateQ_run'_flatten, simulateQ_simulateQ, simulateQ_run'_flatten]
    let φ : ((Party → ℕ) × RevealDhState Sc Pt) →
      ((Party → ℕ) × GameState (HybridState Sc Pt) (HybridMsg Pt)) := fun p => (p.1, p.2.base)
    refine (evalDistEq_simulateQ_run'_of_map _ _ (fun _ => True) φ (fun _ _ _ _ _ => trivial) (fun t ⟨ep, s⟩ _ => ?_) A
      (s := (fun _ => 0, { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b })) trivial).symm
    rcases t with u | (P | P)
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, liftQ, simulateQ_query_apply,
        multiToSingleRevealDhImpl, multiToSingleCkaImpl, QueryImpl.add_apply_inl, StateT.run_lift,
        simulateQ_bind, simulateQ_pure, outerRev, outerCka, StateT.run_bind, map_bind]
      exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, liftQ, simulateQ_query_apply,
        multiToSingleRevealDhImpl, multiToSingleCkaImpl, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hq : decide (q_ep < ep P + 1) = true
      · simp only [hq, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      by_cases hle : ep P + 1 ≤ j
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, StateT.run_bind, StateT.run_lift,
          simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outerRev, outerCka,
          QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl,
          CryptoGames.CKA.oracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_get,
          pure_bind]
        by_cases h1' : (!(s.base.canSend P) || s.base.epoch P + 1 == j + 1) = true <;>
          simp only [h1', ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_lift,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
            simulateQ_pure, simulateQ_stateT_liftProbTo, bind_map_left, map_bind, map_pure] <;> exact EvalDistEq.rfl
      · by_cases heq : (ep P + 1 == j + 1) = true
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, heq, StateT.run_bind, StateT.run_lift,
            simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outerRev, outerCka,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl, revealDhChallImpl,
            CryptoGames.CKA.oracleImpl, CryptoGames.CKA.challImpl, StateT.run_get, pure_bind]
          by_cases h1' : (!(s.base.canSend P) || s.base.epoch P + 1 != j + 1) = true
          · simp only [h1', ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
          cases s.base.b <;> simp only [h1', Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure,
            map_bind, map_pure] <;> exact EvalDistEq.rfl
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, heq, StateT.run_bind, StateT.run_lift,
            simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outerRev, outerCka,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl,
            CryptoGames.CKA.oracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_get,
            pure_bind]
          by_cases h1' : (!(s.base.canSend P) || s.base.epoch P + 1 == j + 1) = true <;>
            simp only [h1', ↓reduceIte, Bool.false_eq_true, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure, map_bind,
                map_pure] <;> exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, liftQ, simulateQ_query_apply,
        multiToSingleRevealDhImpl, multiToSingleCkaImpl, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_lift, simulateQ_bind, simulateQ_pure, outerRev, outerCka, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, revealDhOracleImpl, CryptoGames.CKA.oracleImpl, liftCkaImpl_run,
        CryptoGames.CKA.receiveImpl]
      cases s.base.canReceive P
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      cases s.base.lastMsg <;> simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure] <;> exact EvalDistEq.rfl
  exact h1.trans (revealDhBranch_multiToSingle_eq D K kdf q_ep j b (liftMultiToRevealDh A))

private theorem multiEpochHybrid_le_sum_cka (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (q_ep : ℕ) (A : MultiEpochHybridAdv Pt CKey) :
    multiEpochHybridAdvantage (Sc := Sc) D K kdf q_ep A ≤
      ∑ j ∈ Finset.range q_ep,
        CryptoGames.CKA.advantage (hybridCkaScheme D K kdf) 1 (j + 1)
          (multiToSingleCkaRed q_ep j A) := by
  unfold multiEpochHybridAdvantage
  rw [multiEpochRevealDhAdvantage_eq_boolDist]
  refine (boolDist_telescope
    (fun j => 𝒟[multiEpochRevealDhHybrid D K kdf q_ep j (liftMultiToRevealDh A)]) q_ep).trans ?_
  refine Finset.sum_le_sum fun j _ => le_of_eq ?_
  rw [ckaAdvantage_eq_boolDist,
    (ckaBranch_multiToSingle_eq D K kdf q_ep j true A).evalDist_eq,
    (ckaBranch_multiToSingle_eq D K kdf q_ep j false A).evalDist_eq]; simp

/-- **Broken-DH Multi-Epoch (`q_ep` Epochs) PQ Theorem:**
Over `q_ep` epochs with ALL classical DH scalars exposed via `revealDh`,
`multiEpochRevealDhAdvantage D K kdf q_ep A` is bounded by the sum over `j < q_ep` of the
single-epoch ML-KEM IND-CCA + SPQR KDF PRF + `δ_mlkem` bounds. -/
theorem multiEpochRevealDhAdvantage_le_pq [DecidableEq Pt] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem)
    (q_ep : ℕ) (A : MultiEpochRevealDhAdv Sc Pt CKey) :
    multiEpochRevealDhAdvantage D K kdf q_ep A ≤
      ∑ j ∈ Finset.range q_ep,
        (mlkemIndCcaAdvantage K (redMlKemCca D K kdf (j + 1) (multiToSingleRevealDhRed q_ep j A)) +
         (spqrKdfPrf kdf).prfAdvantage
           (redSpqrKdfPrf D K kdf (j + 1) (multiToSingleRevealDhRed q_ep j A)) +
         δ_mlkem) := by
  rw [multiEpochRevealDhAdvantage_eq_boolDist]
  refine (boolDist_telescope (fun j => 𝒟[multiEpochRevealDhHybrid D K kdf q_ep j A]) q_ep).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  have hstep : 𝒟[multiEpochRevealDhHybrid D K kdf q_ep (j + 1) A].boolDist
      𝒟[multiEpochRevealDhHybrid D K kdf q_ep j A] =
      revealDhAdvantage D K kdf 1 (j + 1) (multiToSingleRevealDhRed q_ep j A) := by
    rw [revealDhAdvantage_eq_boolDist,
      (revealDhBranch_multiToSingle_eq D K kdf q_ep j true A).evalDist_eq,
      (revealDhBranch_multiToSingle_eq D K kdf q_ep j false A).evalDist_eq]; simp
  rw [hstep]
  exact revealDhAdvantage_le_pq D K kdf δ_mlkem hCorr (j + 1) (multiToSingleRevealDhRed q_ep j A)

/-- **Uniform `q_ep · (ε_cca + ε_prf + δ_mlkem)` Broken-DH Multi-Epoch Corollary.** -/
theorem multiEpochRevealDhAdvantage_le_mul_pq [DecidableEq Pt] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (δ_mlkem ε_cca ε_prf : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem)
    (q_ep : ℕ) (A : MultiEpochRevealDhAdv Sc Pt CKey)
    (hCca : ∀ j < q_ep,
      mlkemIndCcaAdvantage K (redMlKemCca D K kdf (j + 1) (multiToSingleRevealDhRed q_ep j A)) ≤ ε_cca)
    (hPrf : ∀ j < q_ep,
      (spqrKdfPrf kdf).prfAdvantage
        (redSpqrKdfPrf D K kdf (j + 1) (multiToSingleRevealDhRed q_ep j A)) ≤ ε_prf) :
    multiEpochRevealDhAdvantage D K kdf q_ep A ≤ (q_ep : ℝ≥0∞) * (ε_cca + ε_prf + δ_mlkem) := by
  refine (multiEpochRevealDhAdvantage_le_pq D K kdf δ_mlkem hCorr q_ep A).trans ?_
  calc _ ≤ ∑ _j ∈ Finset.range q_ep, (ε_cca + ε_prf + δ_mlkem) :=
        Finset.sum_le_sum fun j hj =>
          add_le_add_left (add_le_add (hCca j (Finset.mem_range.mp hj)) (hPrf j (Finset.mem_range.mp hj))) _
    _ = (q_ep : ℝ≥0∞) * (ε_cca + ε_prf + δ_mlkem) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Classical Multi-Epoch (`q_ep` Epochs) Theorem:** requires ONLY `D.Commutes` (zero
assumptions on `K : MlKem`). -/
theorem multiEpochHybridAdvantage_le_classical [SampleableType Pt] (D : DHFun Sc Pt)
    (hD : D.Commutes) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (q_ep : ℕ)
    (A : MultiEpochHybridAdv Pt CKey) :
    multiEpochHybridAdvantage (Sc := Sc) D K kdf q_ep A ≤
      ∑ j ∈ Finset.range q_ep,
        (dhDdhAdvantage D (redDhDdh D K kdf (j + 1) (multiToSingleCkaRed q_ep j A)) +
         (classicalKdfPrf kdf).prfAdvantage
           (redClassicalKdfPrf D K kdf (j + 1) (multiToSingleCkaRed q_ep j A))) :=
  (multiEpochHybrid_le_sum_cka D K kdf q_ep A).trans <|
    Finset.sum_le_sum fun j _ => hybridCkaAdvantage_le_classical D hD K kdf (j + 1) _

/-- **Per-Epoch Multi-Epoch Hybrid `min` Combinator Theorem.** -/
theorem multiEpochHybridAdvantage_le_sum_min [DecidableEq Pt] [SampleableType Pt]
    (D : DHFun Sc Pt) (hD : D.Commutes) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (q_ep : ℕ)
    (A : MultiEpochHybridAdv Pt CKey) :
    multiEpochHybridAdvantage (Sc := Sc) D K kdf q_ep A ≤
      ∑ j ∈ Finset.range q_ep,
        min
          (dhDdhAdvantage D (redDhDdh D K kdf (j + 1) (multiToSingleCkaRed q_ep j A)) +
           (classicalKdfPrf kdf).prfAdvantage
             (redClassicalKdfPrf D K kdf (j + 1) (multiToSingleCkaRed q_ep j A)))
          (mlkemIndCcaAdvantage K
             (redMlKemCca D K kdf (j + 1) (liftToRevealDh (multiToSingleCkaRed q_ep j A))) +
           (spqrKdfPrf kdf).prfAdvantage
             (redSpqrKdfPrf D K kdf (j + 1) (liftToRevealDh (multiToSingleCkaRed q_ep j A))) +
           δ_mlkem) :=
  (multiEpochHybrid_le_sum_cka D K kdf q_ep A).trans <|
    Finset.sum_le_sum fun j _ => hybridCkaAdvantage_le_min D hD K kdf δ_mlkem hCorr (j + 1) _

/-- **Global Multi-Epoch Hybrid `min` Combinator Theorem:**
Over `q_ep` epochs, `multiEpochHybridAdvantage ≤ min (classicalMultiBound) (pqMultiBound)`. -/
theorem multiEpochHybridAdvantage_le_min [DecidableEq Pt] [SampleableType Pt]
    (D : DHFun Sc Pt) (hD : D.Commutes) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (q_ep : ℕ)
    (A : MultiEpochHybridAdv Pt CKey) :
    multiEpochHybridAdvantage (Sc := Sc) D K kdf q_ep A ≤
      min
        (∑ j ∈ Finset.range q_ep,
          (dhDdhAdvantage D (redDhDdh D K kdf (j + 1) (multiToSingleCkaRed q_ep j A)) +
           (classicalKdfPrf kdf).prfAdvantage
             (redClassicalKdfPrf D K kdf (j + 1) (multiToSingleCkaRed q_ep j A))))
        (∑ j ∈ Finset.range q_ep,
          (mlkemIndCcaAdvantage K
             (redMlKemCca D K kdf (j + 1) (multiToSingleRevealDhRed q_ep j (liftMultiToRevealDh A))) +
           (spqrKdfPrf kdf).prfAdvantage
             (redSpqrKdfPrf D K kdf (j + 1) (multiToSingleRevealDhRed q_ep j (liftMultiToRevealDh A))) +
           δ_mlkem)) :=
  le_min
    (multiEpochHybridAdvantage_le_classical D hD K kdf q_ep A)
    (multiEpochRevealDhAdvantage_le_pq D K kdf δ_mlkem hCorr q_ep (liftMultiToRevealDh A))

end MultiEpoch

end Computational.Proofs.Hndl.Spqr.ClassicalAndHybridMin
