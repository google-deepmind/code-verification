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
2. **Single-Epoch Hybrid `min` Combinator (`hybridCkaAdvantage_le_min`):**
   Whenever both classical DH and ML-KEM-768 are active on epoch `tStar`,
   `CKA.advantage (hybridCkaScheme D K kdf) 1 tStar A ≤ min (classicalDdhBound) (pqMlKemBound)`
   — so security holds as long as *either* classical DDH *or* ML-KEM-768 remains hard!
3. **Multi-Epoch Hybrid Bounds over `q_ep` Epochs:**
   - Broken-DH PQ bound (`multiEpochRevealDhAdvantage_le_pq` + uniform `q_ep * (ε_cca + ε_prf + δ_mlkem)`);
   - Classical multi-epoch bound (`multiEpochHybridAdvantage_le_classical`);
   - Multi-epoch Hybrid `min` Combinator (`multiEpochHybridAdvantage_le_sum_min` and
     `multiEpochHybridAdvantage_le_min`).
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
   ckaAdvantage_zero)
open Computational.Proofs.Hndl.Spqr.BrokenDhPqReduction
  (liftProbTo redMlKemCca redSpqrKdfPrf prfAdvantage_eq_boolDist
   revealDhAdvantage_le_pq hybridCkaAdvantage_le_pq)

/-! ## 1. Local Utility Lemmas -/

private theorem liftM_stateT_run {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (x : m α) (s : σ) :
    (liftM x : StateT σ m α).run s = x >>= fun a => pure (a, s) := rfl

private theorem liftTarget_ofLift_run {σ : Type} (u : ℕ) (s : σ) :
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) u).run s =
      (query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s) := rfl

private theorem isQueryBoundP_query_bind {ι α : Type} {spec : OracleSpec.{0, 0} ι}
    {p : ι → Prop} [DecidablePred p] (t : spec.Domain) (mx : spec.Range t → OracleComp spec α)
    (n : ℕ) :
    OracleComp.IsQueryBoundP (query (spec := spec) t >>= mx) p n ↔
      (¬ p t ∨ 0 < n) ∧ ∀ u, OracleComp.IsQueryBoundP (mx u) p (if p t then n - 1 else n) :=
  Iff.rfl

private theorem mem_support_liftTarget_ofLift_run {σ : Type} {u : ℕ} {s : σ}
    {z : unifSpec.Range u × σ}
    (hz : z ∈ support (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) u).run s)) :
    z.2 = s := by
  change z ∈ support ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s)) at hz
  simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
  rcases hz with ⟨_, _, rfl⟩
  rfl

private theorem evalDistEq_bind_swap {α β γ : Type} (p : ProbComp α) (q : ProbComp β)
    (f : α → β → ProbComp γ) :
    (do let a ← p; let b ← q; f a b) =ᵈ (do let b ← q; let a ← p; f a b) := by
  let : MeasurableSpace γ := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap p q f)

private theorem simulateQ_stateT_liftProbTo {ι σ : Type} {S : OracleSpec.{0, 0} ι} {α : Type}
    (dec : QueryImpl S (StateT σ ProbComp)) (p : ProbComp α) (s : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + dec)
      (liftProbTo p)).run s = (·, s) <$> p := by
  unfold liftProbTo
  rw [simulateQ_simulateQ]
  have hfun : (fun q => simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + dec)
      (query (spec := unifSpec + S) (.inl q))) =
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) := by
    funext q; rw [simulateQ_query_apply]; rfl
  rw [hfun]
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u k ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    simp only [StateT.run_bind, map_bind]
    change ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s)) >>=
        (fun p => (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp))
          (k p.1)).run p.2) = _
    simp only [bind_assoc, pure_bind]
    exact bind_congr fun r => ih r

private theorem isQueryBoundP_liftProbTo {ι : Type} {S : OracleSpec.{0, 0} ι} {α : Type}
    (p : ProbComp α) (n : ℕ) :
    OracleComp.IsQueryBoundP (liftProbTo (S := S) p) (fun q => q.isRight) n := by
  unfold liftProbTo
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u k ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    change OracleComp.IsQueryBoundP ((query (spec := unifSpec + S) (.inl u) :
      OracleComp (unifSpec + S) _) >>= fun r =>
      simulateQ (fun u => query (spec := unifSpec + S) (.inl u)) (k r)) _ n
    rw [isQueryBoundP_query_bind]
    exact ⟨Or.inl (by simp), fun r => by simpa using ih r⟩

private def usedCkaEpochGe {State Msg : Type} (bound : ℕ) (s : GameState State Msg) : Bool :=
  decide (bound ≤ max (s.epoch .A) (s.epoch .B))

private theorem max_update_eq_of_le {epoch : Party → ℕ} {P : Party} {n b : ℕ}
    (h1 : max (epoch .A) (epoch .B) < b) (h2 : n < b) :
    max (Function.update epoch P n .A) (Function.update epoch P n .B) < b := by
  cases P <;> simp only [Function.update_self,
    Function.update_of_ne (by decide : Party.B ≠ Party.A),
    Function.update_of_ne (by decide : Party.A ≠ Party.B)] <;> omega

private theorem max_update_ge_of_ge {epoch : Party → ℕ} {P : Party} {n b : ℕ}
    (h1 : b ≤ max (epoch .A) (epoch .B)) (h2 : epoch P ≤ n) :
    b ≤ max (Function.update epoch P n .A) (Function.update epoch P n .B) := by
  cases P <;> simp only [Function.update_self,
    Function.update_of_ne (by decide : Party.B ≠ Party.A),
    Function.update_of_ne (by decide : Party.A ≠ Party.B)] <;> omega

private theorem max_update_self_ge {epoch : Party → ℕ} {P : Party} {n : ℕ} :
    n ≤ max (Function.update epoch P n .A) (Function.update epoch P n .B) := by
  cases P <;> simp only [Function.update_self,
    Function.update_of_ne (by decide : Party.B ≠ Party.A),
    Function.update_of_ne (by decide : Party.A ≠ Party.B)] <;> omega

private theorem epoch_eq_max_of_canSend {State Msg : Type} {s : GameState State Msg} {P : Party}
    (hcs : s.canSend P = true) :
    s.epoch P = max (s.epoch .A) (s.epoch .B) := by
  simp only [GameState.canSend, Bool.and_eq_true, beq_iff_eq] at hcs
  cases P
  · simp only [Party.other_A] at hcs; omega
  · simp only [Party.other_B] at hcs; omega

private theorem epoch_other_le_max {epoch : Party → ℕ} (P : Party) :
    epoch P.other ≤ max (epoch .A) (epoch .B) := by
  cases P <;> simp [Party.other]

private theorem senderOf_other_sendsIn_pred {tStar : ℕ} (ht2 : 2 ≤ tStar) :
    (Party.senderOf tStar).other.sendsIn (tStar - 1) = true := by
  have h1 : (Party.senderOf tStar).sendsIn tStar = true :=
    (party_sendsIn_iff_eq_senderOf _ _).mpr rfl
  have h2 : (Party.senderOf tStar).other.sendsIn tStar = false := by
    rw [party_other_sendsIn, h1]; rfl
  have hsucc : tStar = (tStar - 1) + 1 := by omega
  have h3 : (Party.senderOf tStar).other.sendsIn ((tStar - 1) + 1) = false := hsucc ▸ h2
  rw [party_sendsIn_succ] at h3
  cases h : (Party.senderOf tStar).other.sendsIn (tStar - 1)
  · rw [h] at h3; exact absurd h3 (by decide)
  · rfl

private theorem eq_senderOf_other_of_sendsIn_pred {tStar : ℕ} (ht2 : 2 ≤ tStar) {P : Party}
    (h : P.sendsIn (tStar - 1) = true) :
    P = (Party.senderOf tStar).other := by
  have hR := senderOf_other_sendsIn_pred ht2
  have h1 := (party_sendsIn_iff_eq_senderOf P (tStar - 1)).mp h
  have h2 := (party_sendsIn_iff_eq_senderOf (Party.senderOf tStar).other (tStar - 1)).mp hR
  exact h1.trans h2.symm

private theorem senderOf_sendsIn_pred2 {tStar : ℕ} (ht3 : 3 ≤ tStar) :
    (Party.senderOf tStar).sendsIn (tStar - 2) = true := by
  have h1 : (Party.senderOf tStar).sendsIn tStar = true :=
    (party_sendsIn_iff_eq_senderOf _ _).mpr rfl
  have hstep : tStar = (tStar - 2) + 1 + 1 := by omega
  have h2 : (Party.senderOf tStar).sendsIn ((tStar - 2) + 1 + 1) = true := hstep ▸ h1
  rw [party_sendsIn_succ, party_sendsIn_succ, Bool.not_not] at h2
  exact h2

private theorem eq_senderOf_of_sendsIn_pred2 {tStar : ℕ} (ht3 : 3 ≤ tStar) {P : Party}
    (h : P.sendsIn (tStar - 2) = true) :
    P = Party.senderOf tStar := by
  have hS := senderOf_sendsIn_pred2 ht3
  have h1 := (party_sendsIn_iff_eq_senderOf P (tStar - 2)).mp h
  have h2 := (party_sendsIn_iff_eq_senderOf (Party.senderOf tStar) (tStar - 2)).mp hS
  exact h1.trans h2.symm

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
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc) ProbComp) := fun P => do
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
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc) ProbComp) := fun ⟨P, r⟩ => do
    let (s, _) ← get
    if !(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar) then return none
    let out := cka.send (s.st P) r
    set (s.afterSend P out.1 out.2.1, r.1)
    return some out.2
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc) ProbComp) := fun P => do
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
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc) ProbComp) := fun P => do
    let (s, lastX) ← get
    if !(s.canReceive P) then return none
    match s.lastMsg with
    | none => return none
    | some T =>
      set (s.afterReceive P (cka.receive (s.st P) T).1, lastX)
      return some ()
  let corrH : QueryImpl (Party →ₒ Option (HybridState Sc Pt))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc) ProbComp) := fun P => do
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
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) := fun u =>
    liftM (query (spec := unifSpec + MACScheme.prfSpec MlKemSS CKey) (.inl u) :
      OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey) _)
  let sendH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) := fun P => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if !(s.canSend P) || s.epoch P + 1 == tStar then return none
    let r ← liftM (liftProbTo (S := MACScheme.prfSpec MlKemSS CKey)
      ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)))
    let out := cka.send (s.st P) r
    set (s.afterSend P out.1 out.2.1)
    return some out.2
  let sendAdvH : QueryImpl ((Party × HybridCoins Sc) →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) := fun ⟨P, r⟩ => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if !(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar) then return none
    let out := cka.send (s.st P) r
    set (s.afterSend P out.1 out.2.1)
    return some out.2
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) := fun P => do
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
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) := fun P => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if !(s.canReceive P) then return none
    match s.lastMsg with
    | none => return none
    | some T =>
      set (s.afterReceive P (cka.receive (s.st P) T).1)
      return some ()
  let corrH : QueryImpl (Party →ₒ Option (HybridState Sc Pt))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt))
        (OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey))) := fun P => do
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
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have htPos : 1 ≤ tStar := by
      have : tStar ≠ 0 := by simpa using h0
      omega
    have haux : ∀ {α : Type}
        (oa : OracleComp (unifSpec +
          CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) α)
        (s : GameState (HybridState Sc Pt) (HybridMsg Pt)),
        OracleComp.IsQueryBoundP ((simulateQ (redClassicalKdfPrfImpl D K kdf tStar) oa).run s)
          (fun q => q.isRight) (if usedCkaEpochGe tStar s then 0 else 1) := by
      intro α oa
      induction oa using OracleComp.inductionOn with
      | pure a => intro s; simp
      | query_bind t k ih =>
        intro s
        simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
        change OracleComp.IsQueryBoundP
          (((redClassicalKdfPrfImpl D K kdf tStar t).run s) >>= fun p =>
            (simulateQ (redClassicalKdfPrfImpl D K kdf tStar) (k p.1)).run p.2) _ _
        rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
        · simp only [redClassicalKdfPrfImpl, QueryImpl.add_apply_inl, liftM_stateT_run,
            bind_assoc, pure_bind]
          rw [isQueryBoundP_query_bind]
          exact ⟨Or.inl (by simp), fun r => ih r s⟩
        · simp only [redClassicalKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none s
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
            have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
            have hne : s.epoch P + 1 ≠ tStar := by intro heq; simp [heq] at h1
            have hmax := epoch_eq_max_of_canSend hcs
            exact (OracleComp.isQueryBoundP_bind
              (isQueryBoundP_liftProbTo (S := MACScheme.prfSpec MlKemSS CKey)
                ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)) 0)
              (m := if usedCkaEpochGe tStar s = true then 0 else 1) fun r _ => by
                let out := (hybridCkaScheme D K kdf).send (s.st P) r
                have hused : usedCkaEpochGe tStar (s.afterSend P out.1 out.2.1) =
                    usedCkaEpochGe tStar s := by
                  unfold usedCkaEpochGe GameState.afterSend
                  dsimp only
                  by_cases hge : tStar ≤ max (s.epoch .A) (s.epoch .B)
                  · have hge' := max_update_ge_of_ge (P := P) (n := s.epoch P + 1) (b := tStar)
                      hge (Nat.le_succ _)
                    simp [hge, hge']
                  · have hlt' := max_update_eq_of_le (epoch := s.epoch) (P := P)
                      (n := s.epoch P + 1) (b := tStar) (by omega) (by omega)
                    simp [hge, Nat.not_le.mpr hlt']
                rw [← hused]; exact ih _ _).mono (by omega)
        · simp only [redClassicalKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar)) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none s
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind]
            have hle : s.epoch P + 1 + 2 ≤ tStar := by by_contra h; simp [h] at h1
            let out := (hybridCkaScheme D K kdf).send (s.st P) r
            have hused : usedCkaEpochGe tStar (s.afterSend P out.1 out.2.1) =
                usedCkaEpochGe tStar s := by
              unfold usedCkaEpochGe GameState.afterSend
              dsimp only
              by_cases hge : tStar ≤ max (s.epoch .A) (s.epoch .B)
              · have hge' := max_update_ge_of_ge (P := P) (n := s.epoch P + 1) (b := tStar)
                  hge (Nat.le_succ _)
                simp [hge, hge']
              · have hlt' := max_update_eq_of_le (epoch := s.epoch) (P := P)
                  (n := s.epoch P + 1) (b := tStar) (by omega) (by omega)
                simp [hge, Nat.not_le.mpr hlt']
            rw [← hused]; exact ih _ _
        · simp only [redClassicalKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none s
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
            have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
            have heq : s.epoch P + 1 = tStar := by
              have hne : (s.epoch P + 1 != tStar) = false := by
                cases h : (s.epoch P + 1 != tStar) <;> simp_all
              simpa [bne_iff_ne] using hne
            have hmax := epoch_eq_max_of_canSend hcs
            have hnotU : usedCkaEpochGe tStar s = false := by unfold usedCkaEpochGe; simp; omega
            rw [hnotU]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact (OracleComp.isQueryBoundP_bind
              (isQueryBoundP_liftProbTo (S := MACScheme.prfSpec MlKemSS CKey)
                ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)) 0)
              (m := 1) fun r _ => by
                let kemSS := match (s.st P).2 with
                  | .ek pk => (mlkemEncapsTotal K pk r.2.2).2
                  | .dk _ => defaultMlKemSS
                change OracleComp.IsQueryBoundP
                  ((query (spec := unifSpec + MACScheme.prfSpec MlKemSS CKey) (.inr kemSS) :
                    OracleComp (unifSpec + MACScheme.prfSpec MlKemSS CKey) CKey) >>= fun I => _) _ 1
                rw [isQueryBoundP_query_bind]
                refine ⟨Or.inr (by omega), fun I => ?_⟩
                let out := (hybridCkaScheme D K kdf).send (s.st P) r
                have hused' : usedCkaEpochGe tStar (s.afterSend P out.1 out.2.1) = true := by
                  unfold usedCkaEpochGe GameState.afterSend
                  dsimp only
                  have hge := max_update_self_ge (epoch := s.epoch) (P := P) (n := s.epoch P + 1)
                  simp; omega
                have hih := ih (some (out.2.1, I)) (s.afterSend P out.1 out.2.1)
                rw [hused'] at hih
                exact hih).mono (by omega)
        · simp only [redClassicalKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind]
          cases hcr : s.canReceive P
          · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none s
          · cases hm : s.lastMsg
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
              exact ih none s
            · rename_i T
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                StateT.run_set, StateT.run_pure, pure_bind]
              let rcv := ((hybridCkaScheme D K kdf).receive (s.st P) T).1
              have hused : usedCkaEpochGe tStar (s.afterReceive P rcv) = usedCkaEpochGe tStar s := by
                unfold usedCkaEpochGe GameState.afterReceive
                dsimp only
                have hcrEq : s.epoch P.other = s.epoch P + 1 := by
                  simpa [GameState.canReceive] using hcr
                have hleOther := epoch_other_le_max (epoch := s.epoch) P
                by_cases hge : tStar ≤ max (s.epoch .A) (s.epoch .B)
                · have hge' := max_update_ge_of_ge (P := P) (n := s.epoch P + 1) (b := tStar)
                    hge (Nat.le_succ _)
                  simp [hge, hge']
                · have hlt' := max_update_eq_of_le (epoch := s.epoch) (P := P)
                    (n := s.epoch P + 1) (b := tStar) (by omega) (by omega)
                  simp [hge, Nat.not_le.mpr hlt']
              rw [← hused]; exact ih _ _
        · simp only [redClassicalKdfPrfImpl, QueryImpl.add_apply_inr, StateT.run_bind,
            StateT.run_get, pure_bind]
          by_cases h1 : (s.allowCorr tStar || s.finished 1 tStar P) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih _ s
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih _ s
    have hb0 : OracleComp.IsQueryBoundP
        (liftProbTo (S := MACScheme.prfSpec MlKemSS CKey) ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)))
        (fun q => q.isRight) 0 := isQueryBoundP_liftProbTo _ 0
    exact (OracleComp.isQueryBoundP_bind hb0 (m := 1) fun k _ => by
      change OracleComp.IsQueryBoundP
        (Prod.fst <$> (simulateQ (redClassicalKdfPrfImpl D K kdf tStar) A).run
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)) _ 1
      refine (OracleComp.isQueryBound_map_iff _ _ _ _ _).mpr ?_
      have hinit : usedCkaEpochGe tStar
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false) = false := by
        unfold usedCkaEpochGe CryptoGames.CKA.initState; simp; omega
      have h := haux A (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)
      rw [hinit] at h
      exact h).mono (by omega)

end ClassicalReductions

/-! ## 3. Classical DDH + `ClassicalKdfPrf` Two-Hop Proof -/

section ClassicalProof

variable {Sc Pt CKey : Type} [Zero Pt] [SampleableType Sc]

/-- Fixed-bit branch of the standard ACD19 CKA game on `hybridCkaScheme`. -/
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
  congr 2
  refine bind_congr fun b => ?_
  cases b <;> simp

/-- Parameterized lazy CKA implementation with custom challenge-key generator
`challKey : Pt → MlKemSS → ProbComp CKey`. -/
private def ckaLazyCustomImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (challKey : Pt → MlKemSS → ProbComp CKey) :
    QueryImpl (unifSpec + CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) := fun P => do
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
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp)
  + (CryptoGames.CKA.sendImpl cka tStar
    + CryptoGames.CKA.sendWithAdversaryCoinsImpl cka tStar
    + challH
    + CryptoGames.CKA.receiveImpl cka
    + (CryptoGames.CKA.corrImpl (State := HybridState Sc Pt) (Msg := HybridMsg Pt) 1 tStar))

private def ckaLazyCustomBranch (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (challKey : Pt → MlKemSS → ProbComp CKey)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    ProbComp Bool := do
  let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
  (simulateQ (ckaLazyCustomImpl D K kdf tStar challKey) A).run'
    (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)

/-- Eager-`b` variant (only `chall` scalar pre-sampled). -/
private def ckaEagerBImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (challKey : Pt → MlKemSS → ProbComp CKey) (bSc : Sc) :
    QueryImpl (unifSpec + CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) := fun P => do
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
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp)
  + (CryptoGames.CKA.sendImpl cka tStar
    + CryptoGames.CKA.sendWithAdversaryCoinsImpl cka tStar
    + challH
    + CryptoGames.CKA.receiveImpl cka
    + (CryptoGames.CKA.corrImpl (State := HybridState Sc Pt) (Msg := HybridMsg Pt) 1 tStar))

/-- Fully eager `(aSc, bSc)` variant: for `tStar ≥ 2`, `send` at epoch `tStar - 1` consumes `aSc`
and `chall` at epoch `tStar` consumes `bSc`. -/
private def ckaEagerABImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (challKey : Pt → MlKemSS → ProbComp CKey) (aSc bSc : Sc) :
    QueryImpl (unifSpec + CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  let sendH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) := fun P => do
    let s : GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
    if !(s.canSend P) || s.epoch P + 1 == tStar then return none
    if decide (2 ≤ tStar) && (s.epoch P + 1 == tStar - 1) then
      let seed ← liftM ($ᵗ MlKemSeed : ProbComp MlKemSeed)
      let m ← liftM ($ᵗ MlKemRand : ProbComp MlKemRand)
      let out := cka.send (s.st P) (aSc, (seed, m))
      set (s.afterSend P out.1 out.2.1)
      return some out.2
    else
      let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
      let out := cka.send (s.st P) r
      set (s.afterSend P out.1 out.2.1)
      return some out.2
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) := fun P => do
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
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp)
  + (sendH
    + CryptoGames.CKA.sendWithAdversaryCoinsImpl cka tStar
    + challH
    + CryptoGames.CKA.receiveImpl cka
    + (CryptoGames.CKA.corrImpl (State := HybridState Sc Pt) (Msg := HybridMsg Pt) 1 tStar))

private theorem ckaLazyCustom_real_eq [SampleableType CKey] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    ckaLazyCustomBranch D K kdf tStar (fun dh ss => pure (kdf dh ss)) A =ᵈ
      ckaBranch D K kdf tStar false A := by
  unfold ckaLazyCustomBranch ckaBranch
  refine EvalDistEq.bind_right _ fun k => ?_
  refine evalDistEq_simulateQ_run'_of_map _ _ (fun s => s.b = false) id
    (fun t s hb => ?_) (fun t s hb => ?_) A rfl
  · rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · intro z hz
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inl] at hz
      rw [mem_support_liftTarget_ofLift_run hz]; exact hb
    · intro z hz
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact hb
    · intro z hz
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get,
        pure_bind] at hz
      by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar)) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
        rcases hz with rfl <;> exact hb
    · intro z hz
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact hb
    · intro z hz
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hcr : s.canReceive P
      · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · cases hm : s.lastMsg <;> simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
          rcases hz with rfl <;> exact hb
    · intro z hz
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, CryptoGames.CKA.corrImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (s.allowCorr tStar || s.finished 1 tStar P) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, mem_support_pure_iff] at hz <;>
        rcases hz with rfl <;> exact hb
  · rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · simp [ckaLazyCustomImpl]
    · simp [ckaLazyCustomImpl, CryptoGames.CKA.oracleImpl]
    · simp [ckaLazyCustomImpl, CryptoGames.CKA.oracleImpl]
    · simp only [id_eq, ckaLazyCustomImpl, CryptoGames.CKA.oracleImpl, CryptoGames.CKA.challImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
        pure_bind]
      by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, hb, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_bind, map_pure]
        refine EvalDistEq.bind_right _ fun r => ?_
        cases hst : (s.st P).2 <;> simp [hst, hybridCkaScheme]
    · simp [ckaLazyCustomImpl, CryptoGames.CKA.oracleImpl]
    · simp [ckaLazyCustomImpl, CryptoGames.CKA.oracleImpl]

private theorem ckaLazyCustom_unif_eq [SampleableType CKey] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    ckaLazyCustomBranch D K kdf tStar (fun _ _ => ($ᵗ CKey : ProbComp CKey)) A =ᵈ
      ckaBranch D K kdf tStar true A := by
  unfold ckaLazyCustomBranch ckaBranch
  refine EvalDistEq.bind_right _ fun k => ?_
  let φ : GameState (HybridState Sc Pt) (HybridMsg Pt) → GameState (HybridState Sc Pt) (HybridMsg Pt) :=
    fun s => { s with b := true }
  refine evalDistEq_simulateQ_run'_of_map _ _ (fun _ => True) φ
    (fun _ _ _ _ _ => trivial) (fun t s _ => ?_) A trivial
  rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
  · exact liftTarget_ofLift_map φ u s
  · simp only [ckaLazyCustomImpl, CryptoGames.CKA.oracleImpl, CryptoGames.CKA.sendImpl,
      QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    have hcsEq : (φ s).canSend P = s.canSend P := rfl
    have hepEq : (φ s).epoch P = s.epoch P := rfl
    rw [hcsEq, hepEq]
    by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
    · simp [h1, φ]
    · simp [h1, φ, GameState.afterSend]
  · simp only [ckaLazyCustomImpl, CryptoGames.CKA.oracleImpl,
      CryptoGames.CKA.sendWithAdversaryCoinsImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      StateT.run_bind, StateT.run_get, pure_bind]
    have hcsEq : (φ s).canSend P = s.canSend P := rfl
    have hepEq : (φ s).epoch P = s.epoch P := rfl
    rw [hcsEq, hepEq]
    by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar)) = true <;>
      simp [h1, φ, GameState.afterSend]
  · simp only [ckaLazyCustomImpl, CryptoGames.CKA.oracleImpl, CryptoGames.CKA.challImpl,
      QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    have hcsEq : (φ s).canSend P = s.canSend P := rfl
    have hepEq : (φ s).epoch P = s.epoch P := rfl
    rw [hcsEq, hepEq]
    by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
    · simp [h1, φ]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
        StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_bind, map_pure, φ]
      refine EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun I' => ?_
      cases hst : (s.st P).2 <;> simp [hst, hybridCkaScheme, GameState.afterSend]
  · simp only [ckaLazyCustomImpl, CryptoGames.CKA.oracleImpl, CryptoGames.CKA.receiveImpl,
      QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    have hcrEq : (φ s).canReceive P = s.canReceive P := rfl
    have hmEq : (φ s).lastMsg = s.lastMsg := rfl
    rw [hcrEq, hmEq]
    cases hcr : s.canReceive P
    · simp [φ]
    · cases hm : s.lastMsg <;> simp [φ, GameState.afterReceive]
  · simp only [ckaLazyCustomImpl, CryptoGames.CKA.oracleImpl, CryptoGames.CKA.corrImpl,
      QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind]
    have haEq : (φ s).allowCorr tStar = s.allowCorr tStar := rfl
    have hfEq : (φ s).finished 1 tStar P = s.finished 1 tStar P := rfl
    rw [haEq, hfEq]
    by_cases h1 : (s.allowCorr tStar || s.finished 1 tStar P) = true <;> simp [h1, φ]

/-- Generic `usedCkaEpochGe` preservation for the 5 non-chall queries of `ckaLazyCustomImpl` /
`ckaEagerBImpl` / `ckaEagerABImpl` when `bound ≤ tStar`. -/
private theorem cka_usedEpochGe_send {D : DHFun Sc Pt} {K : MlKem} {kdf : Pt → MlKemSS → CKey}
    {tStar bound : ℕ} {P : Party} {s : GameState (HybridState Sc Pt) (HybridMsg Pt)}
    (hge : bound ≤ max (s.epoch .A) (s.epoch .B))
    {z : Option (HybridMsg Pt × CKey) × GameState (HybridState Sc Pt) (HybridMsg Pt)}
    (hz : z ∈ support ((CryptoGames.CKA.sendImpl (hybridCkaScheme D K kdf) tStar P).run s)) :
    usedCkaEpochGe bound z.2 = true := by
  simp only [CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
    rcases hz with rfl; simpa [usedCkaEpochGe] using hge
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
      StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
      mem_support_pure_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    simpa [usedCkaEpochGe, GameState.afterSend] using
      max_update_ge_of_ge (P := P) (n := s.epoch P + 1) hge (Nat.le_succ _)

private theorem cka_usedEpochGe_send_lt {D : DHFun Sc Pt} {K : MlKem} {kdf : Pt → MlKemSS → CKey}
    {tStar : ℕ} {P : Party} {s : GameState (HybridState Sc Pt) (HybridMsg Pt)}
    (hlt : max (s.epoch .A) (s.epoch .B) < tStar)
    {z : Option (HybridMsg Pt × CKey) × GameState (HybridState Sc Pt) (HybridMsg Pt)}
    (hz : z ∈ support ((CryptoGames.CKA.sendImpl (hybridCkaScheme D K kdf) tStar P).run s)) :
    usedCkaEpochGe tStar z.2 = false := by
  simp only [CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
    rcases hz with rfl; simp [usedCkaEpochGe, Nat.not_le.mpr hlt]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
      StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
      mem_support_pure_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
    have hne : s.epoch P + 1 ≠ tStar := by intro heq; simp [heq] at h1
    have hm := epoch_eq_max_of_canSend hcs
    have hlt' := max_update_eq_of_le (epoch := s.epoch) (P := P) (n := s.epoch P + 1) (b := tStar)
      hlt (by omega)
    simp [usedCkaEpochGe, GameState.afterSend, Nat.not_le.mpr hlt']

omit [SampleableType Sc] in
private theorem cka_usedEpochGe_sendAdv {D : DHFun Sc Pt} {K : MlKem} {kdf : Pt → MlKemSS → CKey}
    {tStar bound : ℕ} {P : Party} {r : HybridCoins Sc}
    {s : GameState (HybridState Sc Pt) (HybridMsg Pt)} (hb : bound ≤ tStar)
    {z : Option (HybridMsg Pt × CKey) × GameState (HybridState Sc Pt) (HybridMsg Pt)}
    (hz : z ∈ support ((CryptoGames.CKA.sendWithAdversaryCoinsImpl (hybridCkaScheme D K kdf)
      tStar (P, r)).run s)) :
    (bound ≤ max (s.epoch .A) (s.epoch .B) → usedCkaEpochGe bound z.2 = true) ∧
    (max (s.epoch .A) (s.epoch .B) < bound → tStar - 1 ≤ bound → usedCkaEpochGe bound z.2 = false) := by
  simp only [CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get,
    pure_bind] at hz
  by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar)) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
    rcases hz with rfl
    exact ⟨fun hge => by simpa [usedCkaEpochGe] using hge,
           fun hlt _ => by simp [usedCkaEpochGe, Nat.not_le.mpr hlt]⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
      StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
    rcases hz with rfl
    have hle : s.epoch P + 1 + 2 ≤ tStar := by by_contra h; simp [h] at h1
    refine ⟨fun hge => ?_, fun hlt hlb => ?_⟩
    · simpa [usedCkaEpochGe, GameState.afterSend] using
        max_update_ge_of_ge (P := P) (n := s.epoch P + 1) hge (Nat.le_succ _)
    · have hlt' := max_update_eq_of_le (epoch := s.epoch) (P := P) (n := s.epoch P + 1)
        (b := bound) hlt (by omega)
      simp [usedCkaEpochGe, GameState.afterSend, Nat.not_le.mpr hlt']

omit [SampleableType Sc] in
private theorem cka_usedEpochGe_recv {D : DHFun Sc Pt} {K : MlKem} {kdf : Pt → MlKemSS → CKey}
    {bound : ℕ} {P : Party} {s : GameState (HybridState Sc Pt) (HybridMsg Pt)}
    {z : Option Unit × GameState (HybridState Sc Pt) (HybridMsg Pt)}
    (hz : z ∈ support ((CryptoGames.CKA.receiveImpl (hybridCkaScheme D K kdf) P).run s)) :
    (bound ≤ max (s.epoch .A) (s.epoch .B) → usedCkaEpochGe bound z.2 = true) ∧
    (max (s.epoch .A) (s.epoch .B) < bound → usedCkaEpochGe bound z.2 = false) := by
  simp only [CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases hcr : s.canReceive P
  · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
    rcases hz with rfl
    exact ⟨fun hge => by simpa [usedCkaEpochGe] using hge,
           fun hlt => by simp [usedCkaEpochGe, Nat.not_le.mpr hlt]⟩
  · cases hm : s.lastMsg
    · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
        mem_support_pure_iff] at hz
      rcases hz with rfl
      exact ⟨fun hge => by simpa [usedCkaEpochGe] using hge,
             fun hlt => by simp [usedCkaEpochGe, Nat.not_le.mpr hlt]⟩
    · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
      rcases hz with rfl
      have hcrEq : s.epoch P.other = s.epoch P + 1 := by simpa [GameState.canReceive] using hcr
      have hleOther := epoch_other_le_max (epoch := s.epoch) P
      refine ⟨fun hge => ?_, fun hlt => ?_⟩
      · simpa [usedCkaEpochGe, GameState.afterReceive] using
          max_update_ge_of_ge (P := P) (n := s.epoch P + 1) hge (Nat.le_succ _)
      · have hlt' := max_update_eq_of_le (epoch := s.epoch) (P := P) (n := s.epoch P + 1)
          (b := bound) hlt (by omega)
        simp [usedCkaEpochGe, GameState.afterReceive, Nat.not_le.mpr hlt']

omit [Zero Pt] [SampleableType Sc] in
private theorem cka_usedEpochGe_corr {tStar : ℕ} {P : Party}
    {s : GameState (HybridState Sc Pt) (HybridMsg Pt)}
    {z : Option (HybridState Sc Pt) × GameState (HybridState Sc Pt) (HybridMsg Pt)}
    (hz : z ∈ support ((CryptoGames.CKA.corrImpl (State := HybridState Sc Pt)
      (Msg := HybridMsg Pt) 1 tStar P).run s)) :
    z.2 = s := by
  simp only [CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases h1 : (s.allowCorr tStar || s.finished 1 tStar P) = true <;>
    simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, mem_support_pure_iff] at hz <;>
    rcases hz with rfl <;> rfl

/-- Eager-`bSc` vs lazy `ckaLazyCustomImpl`. -/
private theorem ckaEagerB_eq_lazy (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (challKey : Pt → MlKemSS → ProbComp CKey)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
    (k : HybridKey Sc) :
    (do
        let bSc ← ($ᵗ Sc : ProbComp Sc)
        (simulateQ (ckaEagerBImpl D K kdf tStar challKey bSc) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)) =ᵈ
      (simulateQ (ckaLazyCustomImpl D K kdf tStar challKey) A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false) := by
  refine eager_eq_lazy_single_use
    (ckaLazyCustomImpl D K kdf tStar challKey)
    (ckaEagerBImpl D K kdf tStar challKey)
    (usedCkaEpochGe tStar)
    (fun bSc t s hu => ?_) (fun t s hu => ?_) A _
    (by unfold usedCkaEpochGe CryptoGames.CKA.initState; simp; omega)
  · have hge : tStar ≤ max (s.epoch .A) (s.epoch .B) := by simpa [usedCkaEpochGe] using hu
    rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · refine ⟨by simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inl] at hz
      rw [mem_support_liftTarget_ofLift_run hz]; exact hu
    · refine ⟨by simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact cka_usedEpochGe_send hge hz
    · refine ⟨by simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact (cka_usedEpochGe_sendAdv (le_refl tStar) hz).1 hge
    · have href : (!(s.canSend P) || s.epoch P + 1 != tStar) = true := by
        cases hcs : s.canSend P
        · simp
        · have hm := epoch_eq_max_of_canSend hcs; simp only [Bool.not_true, Bool.false_or, bne_iff_ne]; omega
      refine ⟨by simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, href, ↓reduceIte],
        fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind, href, ↓reduceIte, StateT.run_pure,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact hu
    · refine ⟨by simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact (cka_usedEpochGe_recv hz).1 hge
    · refine ⟨by simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inr], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr] at hz
      rw [cka_usedEpochGe_corr hz]; exact hu
  · have hlt : max (s.epoch .A) (s.epoch .B) < tStar := by
      have : ¬(tStar ≤ max (s.epoch .A) (s.epoch .B)) := by simpa [usedCkaEpochGe] using hu
      omega
    rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · left; intro _; refine ⟨by simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inl],
        fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inl] at hz
      rw [mem_support_liftTarget_ofLift_run hz]; exact hu
    · left; intro _; refine ⟨by simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact cka_usedEpochGe_send_lt hlt hz
    · left; intro _; refine ⟨by simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact (cka_usedEpochGe_sendAdv (le_refl tStar) hz).2 hlt (by omega)
    · by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
      · left; intro bSc
        refine ⟨by simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte],
          fun z hz => ?_⟩
        simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte, StateT.run_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · right
        have heq : s.epoch P + 1 = tStar := by
          have hne : (s.epoch P + 1 != tStar) = false := by
            cases h : (s.epoch P + 1 != tStar) <;> simp_all
          simpa [bne_iff_ne] using hne
        refine ⟨?_, fun bSc z hz => ?_⟩
        · simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, h1,
            Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
            bind_assoc]
          refine EvalDistEq.trans ?_
            ((evalDistEq_uniformSample_hybridCoins (Sc := Sc)).bind_left _).symm
          simp only [bind_assoc, pure_bind]
          exact EvalDistEq.rfl
        · simp only [ckaEagerBImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true, ↓reduceIte,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, _, _, _, _, rfl⟩
          unfold usedCkaEpochGe GameState.afterSend
          dsimp only
          have hge := max_update_self_ge (epoch := s.epoch) (P := P) (n := s.epoch P + 1)
          simp; omega
    · left; intro _; refine ⟨by simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact (cka_usedEpochGe_recv hz).2 hlt
    · left; intro _; refine ⟨by simp only [ckaEagerBImpl, ckaLazyCustomImpl, QueryImpl.add_apply_inr],
        fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr] at hz
      rw [cka_usedEpochGe_corr hz]; exact hu

/-- Eager-`(aSc, bSc)` vs eager-`bSc` (for `2 ≤ tStar`). -/
private theorem ckaEagerAB_eq_eagerB (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht2 : 2 ≤ tStar) (challKey : Pt → MlKemSS → ProbComp CKey)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
    (k : HybridKey Sc) (bSc : Sc) :
    (do
        let aSc ← ($ᵗ Sc : ProbComp Sc)
        (simulateQ (ckaEagerABImpl D K kdf tStar challKey aSc bSc) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)) =ᵈ
      (simulateQ (ckaEagerBImpl D K kdf tStar challKey bSc) A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false) := by
  refine eager_eq_lazy_single_use
    (ckaEagerBImpl D K kdf tStar challKey bSc)
    (fun aSc => ckaEagerABImpl D K kdf tStar challKey aSc bSc)
    (usedCkaEpochGe (tStar - 1))
    (fun aSc t s hu => ?_) (fun t s hu => ?_) A _
    (by unfold usedCkaEpochGe CryptoGames.CKA.initState; simp; omega)
  · have hge : tStar - 1 ≤ max (s.epoch .A) (s.epoch .B) := by simpa [usedCkaEpochGe] using hu
    rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · refine ⟨by simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaEagerBImpl, QueryImpl.add_apply_inl] at hz
      rw [mem_support_liftTarget_ofLift_run hz]; exact hu
    · refine ⟨?_, fun z hz => ?_⟩
      · simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
        · simp only [h1, ↓reduceIte]
        · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
          have hm := epoch_eq_max_of_canSend hcs
          have hne : (s.epoch P + 1 == tStar - 1) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          simp only [h1, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [ckaEagerBImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
        exact cka_usedEpochGe_send hge hz
    · refine ⟨by simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaEagerBImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact (cka_usedEpochGe_sendAdv (by omega) hz).1 hge
    · refine ⟨by simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaEagerBImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, _, _, _, _, rfl⟩
        simpa [usedCkaEpochGe, GameState.afterSend] using
          max_update_ge_of_ge (P := P) (n := s.epoch P + 1) hge (Nat.le_succ _)
    · refine ⟨by simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaEagerBImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact (cka_usedEpochGe_recv hz).1 hge
    · refine ⟨by simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr], fun z hz => ?_⟩
      simp only [ckaEagerBImpl, QueryImpl.add_apply_inr] at hz
      rw [cka_usedEpochGe_corr hz]; exact hu
  · have hlt : max (s.epoch .A) (s.epoch .B) < tStar - 1 := by
      have : ¬(tStar - 1 ≤ max (s.epoch .A) (s.epoch .B)) := by simpa [usedCkaEpochGe] using hu
      omega
    rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · left; intro _; refine ⟨by simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inl],
        fun z hz => ?_⟩
      simp only [ckaEagerBImpl, QueryImpl.add_apply_inl] at hz
      rw [mem_support_liftTarget_ofLift_run hz]; exact hu
    · by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
      · left; intro aSc
        refine ⟨by simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get,
          pure_bind, h1, ↓reduceIte], fun z hz => ?_⟩
        simp only [ckaEagerBImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte,
          StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · by_cases h2 : (s.epoch P + 1 == tStar - 1) = true
        · right
          have heq : s.epoch P + 1 = tStar - 1 := by simpa using h2
          refine ⟨?_, fun aSc z hz => ?_⟩
          · simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get,
              pure_bind, h1, h2, ht2, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc]
            refine EvalDistEq.trans ?_
              ((evalDistEq_uniformSample_hybridCoins (Sc := Sc)).bind_left _).symm
            simp only [bind_assoc, pure_bind]
            exact EvalDistEq.rfl
          · simp only [ckaEagerABImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind, h1, h2, ht2, decide_true, Bool.true_and,
              Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
              bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, _, _, rfl⟩
            unfold usedCkaEpochGe GameState.afterSend
            dsimp only
            have hge := max_update_self_ge (epoch := s.epoch) (P := P) (n := s.epoch P + 1)
            simp; omega
        · left; intro aSc
          refine ⟨by simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get,
            pure_bind, h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte], fun z hz => ?_⟩
          simp only [ckaEagerBImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind, h1,
            Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
            bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
          have hm := epoch_eq_max_of_canSend hcs
          have hne : s.epoch P + 1 ≠ tStar - 1 := by intro heq; simp [heq] at h2
          have hlt' := max_update_eq_of_le (epoch := s.epoch) (P := P) (n := s.epoch P + 1)
            (b := tStar - 1) hlt (by omega)
          simp [usedCkaEpochGe, GameState.afterSend, Nat.not_le.mpr hlt']
    · left; intro _; refine ⟨by simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaEagerBImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact (cka_usedEpochGe_sendAdv (by omega) hz).2 hlt (le_refl _)
    · left; intro _; refine ⟨by simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      have hne : (s.epoch P + 1 != tStar) = true := by
        have hleP : s.epoch P ≤ max (s.epoch .A) (s.epoch .B) := by cases P <;> simp
        simp only [bne_iff_ne]; omega
      simp only [ckaEagerBImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind, hne, Bool.or_true, ↓reduceIte, StateT.run_pure,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact hu
    · left; intro _; refine ⟨by simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaEagerBImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact (cka_usedEpochGe_recv hz).2 hlt
    · left; intro _; refine ⟨by simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr],
        fun z hz => ?_⟩
      simp only [ckaEagerBImpl, QueryImpl.add_apply_inr] at hz
      rw [cka_usedEpochGe_corr hz]; exact hu

/-- Whether party `P` currently holds a hidden DDH challenge scalar (`a` at `R*, t* - 1` or `b`
at `S*, t*`). -/
private def isHiddenDhParty (tStar : ℕ) (epoch : Party → ℕ) (P : Party) : Bool :=
  (P == (Party.senderOf tStar).other && epoch P == tStar - 1) ||
  (P == Party.senderOf tStar && epoch P == tStar)

private theorem not_isHiddenDhParty_of_canSend {State Msg : Type} {s : GameState State Msg}
    {tStar : ℕ} (ht : 1 ≤ tStar) {P : Party} (hcs : s.canSend P = true) :
    isHiddenDhParty tStar s.epoch P = false := by
  have hsends : P.sendsIn (s.epoch P + 1) = true :=
    ((by simpa [GameState.canSend] using hcs : _ ∧ _)).2
  have hS : (Party.senderOf tStar).sendsIn tStar = true :=
    (party_sendsIn_iff_eq_senderOf _ _).mpr rfl
  have hR : (Party.senderOf tStar).other.sendsIn tStar = false := by
    rw [party_other_sendsIn, hS]; rfl
  have hSsucc : (Party.senderOf tStar).sendsIn (tStar + 1) = false := by
    rw [party_sendsIn_succ, hS]; rfl
  unfold isHiddenDhParty
  by_cases h1 : P = (Party.senderOf tStar).other ∧ s.epoch P = tStar - 1
  · have hstep : s.epoch P + 1 = tStar := by omega
    rw [hstep, h1.1] at hsends
    exact absurd hsends (by rw [hR]; decide)
  · by_cases h2 : P = Party.senderOf tStar ∧ s.epoch P = tStar
    · rw [h2.2, h2.1] at hsends
      exact absurd hsends (by rw [hSsucc]; decide)
    · simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      constructor
      · by_cases hP : P = (Party.senderOf tStar).other
        · right; intro he; exact h1 ⟨hP, he⟩
        · left; exact hP
      · by_cases hP : P = Party.senderOf tStar
        · right; intro he; exact h2 ⟨hP, he⟩
        · left; exact hP

private theorem not_isHiddenDhParty_of_corr {State Msg : Type} {s : GameState State Msg}
    {tStar : ℕ} (ht : 1 ≤ tStar) {P : Party}
    (hc : (s.allowCorr tStar || s.finished 1 tStar P) = true) :
    isHiddenDhParty tStar s.epoch P = false := by
  simp only [Bool.or_eq_true, GameState.allowCorr, GameState.finished, decide_eq_true_eq] at hc
  have hleP : s.epoch P ≤ max (s.epoch .A) (s.epoch .B) := by cases P <;> simp
  unfold isHiddenDhParty
  have hne1 : s.epoch P ≠ tStar - 1 := by omega
  have hne2 : s.epoch P ≠ tStar := by omega
  simp [hne1, hne2]

private theorem not_isHiddenDhParty_afterReceive {epoch : Party → ℕ}
    (hPP : PingPongInv epoch) {tStar : ℕ} (ht : 1 ≤ tStar) {P : Party}
    (hcr : (epoch P.other == epoch P + 1) = true) :
    isHiddenDhParty tStar (Function.update epoch P (epoch P + 1)) P = false := by
  have hns := not_sendsIn_of_canReceive hPP hcr
  unfold isHiddenDhParty
  simp only [Function.update_self, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · by_cases hP : P = (Party.senderOf tStar).other
    · right; intro he
      have ht2 : 2 ≤ tStar := by omega
      have hR := senderOf_other_sendsIn_pred ht2
      rw [he, hP] at hns
      exact absurd hns (by rw [hR]; decide)
    · left; exact hP
  · by_cases hP : P = Party.senderOf tStar
    · right; intro he
      have hS : (Party.senderOf tStar).sendsIn tStar = true :=
        (party_sendsIn_iff_eq_senderOf _ _).mpr rfl
      rw [he, hP] at hns
      exact absurd hns (by rw [hS]; decide)
    · left; exact hP

/-- Coupling relation between `redDhDdhImpl`'s `(s₁, lastX)` and `ckaEagerABImpl`'s `s₂` for
fixed DDH challenge `(aSc, bSc, Z)`. -/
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

/-- Core coupling for Classical Hop 1: for fixed `(aSc, bSc, Z)` and challenge-key mode `ck`,
`redDhDdh (D.dh aSc D.base) (D.dh bSc D.base) Z` has the exact same distribution as eager-`(aSc, bSc)`
CKA with `challKey := fun _ ss => pure (kdf Z ss)` (when `Z = D.dh bSc (D.dh aSc D.base)` this
matches the real game; when `Z ← $ᵗ Pt` it matches `G_1`). -/
private theorem redDhDdh_eq_eagerAB (D : DHFun Sc Pt) (hD : D.Commutes) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
    (aSc bSc : Sc) (Z : Pt) (challKey : Pt → MlKemSS → ProbComp CKey)
    (hck : ∀ ss, challKey (D.dh bSc (D.dh aSc D.base)) ss = pure (kdf Z ss)) :
    redDhDdh D K kdf tStar A (D.dh aSc D.base) (D.dh bSc D.base) Z =ᵈ
      (do
        let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
        let initK ← if tStar == 1 then pure (aSc, s₀) else do
          let x₀ ← ($ᵗ Sc : ProbComp Sc)
          pure (x₀, s₀)
        (simulateQ (ckaEagerABImpl D K kdf tStar challKey aSc bSc) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false)) := by
  have hne0 : (tStar == 0) = false := by simp; omega
  unfold redDhDdh
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  have hS_ne_R : Party.senderOf tStar ≠ (Party.senderOf tStar).other := by
    cases Party.senderOf tStar <;> decide
  have hbody : ∀ (xDummy : Sc),
      (do
        let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
        let initPair : GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc ←
          if tStar == 1 then
            let kp₀ := mlkemKeyGen K s₀
            pure ({ b := false,
                    st := fun P => match P with
                      | .A => (.pub (D.dh aSc D.base), .ek kp₀.1)
                      | .B => (.exp xDummy, .dk kp₀.2) }, xDummy)
          else do
            let x₀ ← ($ᵗ Sc : ProbComp Sc)
            pure (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) (x₀, s₀) false, x₀)
        (simulateQ (redDhDdhImpl D K kdf tStar xDummy (D.dh aSc D.base) (D.dh bSc D.base) Z) A).run'
          initPair) =ᵈ
      (do
        let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
        let initK ← if tStar == 1 then pure (aSc, s₀) else do
          let x₀ ← ($ᵗ Sc : ProbComp Sc)
          pure (x₀, s₀)
        (simulateQ (ckaEagerABImpl D K kdf tStar challKey aSc bSc) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false)) := by
    intro xDummy
    refine EvalDistEq.bind_right _ fun s₀ => ?_
    have hcouple : ∀ (x₀ : Sc),
        let initPair : GameState (HybridState Sc Pt) (HybridMsg Pt) × Sc :=
          if tStar == 1 then
            let kp₀ := mlkemKeyGen K s₀
            ({ b := false,
               st := fun P => match P with
                 | .A => (.pub (D.dh aSc D.base), .ek kp₀.1)
                 | .B => (.exp xDummy, .dk kp₀.2) }, xDummy)
          else
            (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) (x₀, s₀) false, x₀)
        let initK := if tStar == 1 then (aSc, s₀) else (x₀, s₀)
        (simulateQ (redDhDdhImpl D K kdf tStar xDummy (D.dh aSc D.base) (D.dh bSc D.base) Z) A).run'
          initPair =ᵈ
        (simulateQ (ckaEagerABImpl D K kdf tStar challKey aSc bSc) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false) := by
      intro x₀ initPair initK
      have hinitRel : DhRedRel D tStar aSc bSc initPair
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false) := by
        refine ⟨pingPongInv_init, roleInv_init D K kdf _, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · by_cases h1 : tStar == 1 <;> simp [initPair, h1, CryptoGames.CKA.initState]
        · by_cases h1 : tStar == 1 <;> simp [initPair, h1, CryptoGames.CKA.initState]
        · by_cases h1 : tStar == 1 <;> simp [initPair, h1, CryptoGames.CKA.initState]
        · intro P
          by_cases h1 : tStar == 1
          · cases P <;> simp [initPair, initK, h1, CryptoGames.CKA.initState, hybridCkaScheme]
          · simp [initPair, initK, h1]
        · intro P hnot
          by_cases h1 : tStar == 1
          · have ht1 : tStar = 1 := by simpa using h1
            subst ht1
            cases P
            · simp [initPair, initK, CryptoGames.CKA.initState, hybridCkaScheme, dhScheme]
            · simp [isHiddenDhParty, CryptoGames.CKA.initState, Party.senderOf] at hnot
          · simp [initPair, initK, h1]
        · intro ht2 heR _
          have h2 : tStar = 2 := by simp [CryptoGames.CKA.initState] at heR; omega
          subst h2
          simp [initPair, initK, CryptoGames.CKA.initState, Party.senderOf, hybridCkaScheme,
            dhScheme]
        · intro ht3 heS _; simp [CryptoGames.CKA.initState] at heS; omega
        · intro ht2 heR _; simp [CryptoGames.CKA.initState] at heR; omega
        · intro heS
          have h1 : tStar = 1 := by simp [CryptoGames.CKA.initState] at heS; omega
          subst h1
          simp [initK, CryptoGames.CKA.initState, Party.senderOf, hybridCkaScheme, dhScheme]
      refine evalDistEq_simulateQ_run'_of_rel _ _ (DhRedRel D tStar aSc bSc)
        (fun t ⟨s₁, lastX⟩ s₂ hR k₁ k₂ hk => ?_) A hinitRel
      have hepEq : s₁.epoch = s₂.epoch := hR.epochEq
      have hlmEq : s₁.lastMsg = s₂.lastMsg := hR.lastMsgEq
      have hkemEq : ∀ Q, (s₁.st Q).2 = (s₂.st Q).2 := hR.kemEq
      have hcanSendEq : ∀ P, s₁.canSend P = s₂.canSend P := fun P => by
        simp [GameState.canSend, hepEq]
      have hcanRecvEq : ∀ P, s₁.canReceive P = s₂.canReceive P := fun P => by
        simp [GameState.canReceive, hepEq]
      have hallowEq : s₁.allowCorr tStar = s₂.allowCorr tStar := by
        simp [GameState.allowCorr, hepEq]
      have hfinEq : ∀ P, s₁.finished 1 tStar P = s₂.finished 1 tStar P := fun P => by
        simp [GameState.finished, hepEq]
      rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
      · simp only [redDhDdhImpl, ckaEagerABImpl, QueryImpl.add_apply_inl]
        change ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, (s₁, lastX))) >>=
            (fun z => k₁ z.1 z.2) =ᵈ
          ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s₂)) >>=
            (fun z => k₂ z.1 z.2)
        simp only [bind_assoc, pure_bind]
        exact EvalDistEq.bind_right _ fun a => hk a (s₁, lastX) s₂ hR
      · simp only [redDhDdhImpl, ckaEagerABImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hcanSendEq, hepEq]
        by_cases h1 : (!(s₂.canSend P) || s₂.epoch P + 1 == tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
          exact hk none (s₁, lastX) s₂ hR
        · have hcs : s₂.canSend P = true := by cases h : s₂.canSend P <;> simp_all
          have hcsAnd : s₂.epoch P = s₂.epoch P.other ∧ P.sendsIn (s₂.epoch P + 1) = true := by
            simpa [GameState.canSend] using hcs
          have hstEq : s₁.st P = s₂.st P :=
            dhRedRel_st_eq_of_not_hid hR (not_isHiddenDhParty_of_canSend ht hcs)
          by_cases h2 : (decide (2 ≤ tStar) && (s₂.epoch P + 1 == tStar - 1)) = true
          · have ht2 : 2 ≤ tStar := by simp at h2; exact h2.1
            have heq : s₂.epoch P + 1 = tStar - 1 := by simp at h2; exact h2.2
            have hPR : P = (Party.senderOf tStar).other :=
              eq_senderOf_other_of_sendsIn_pred ht2 (heq ▸ hcsAnd.2)
            have heS : s₂.epoch (Party.senderOf tStar) = tStar - 2 := by
              have h1' := hcsAnd.1
              have h2' := heq
              rw [hPR] at h1' h2'
              rw [Party.other_other] at h1'
              omega
            have hdhPre : (s₂.st P).1 = .pub (D.dh lastX D.base) := by
              rw [hPR]; exact hR.preAPubAtRecv ht2 (by rw [← hPR]; omega) heS
            simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
            refine EvalDistEq.bind_right _ fun seed => EvalDistEq.bind_right _ fun m => ?_
            have hdhComm : D.dh lastX (D.dh aSc D.base) = D.dh aSc (D.dh lastX D.base) :=
              hD lastX aSc
            have hPair : (((D.dh aSc D.base, (mlkemKeyGen K seed).1,
                (match (s₁.st P).2 with
                  | .ek pk => mlkemEncapsTotal K pk m
                  | .dk _ => (defaultMlKemCt, defaultMlKemSS)).1),
                kdf (match (s₁.st P).1 with | .pub _ => D.dh lastX (D.dh aSc D.base) | .exp _ => 0)
                  (match (s₁.st P).2 with
                    | .ek pk => mlkemEncapsTotal K pk m
                    | .dk _ => (defaultMlKemCt, defaultMlKemSS)).2)) =
                ((hybridCkaScheme D K kdf).send (s₂.st P) (aSc, (seed, m))).2 := by
              rw [hstEq]
              cases hst2 : (s₂.st P).2 <;>
                simp [hybridCkaScheme, dhScheme, hdhPre, hst2, hdhComm]
            rw [hPair]
            refine hk _ _ _ ?_
            refine ⟨pingPongInv_afterSend hR.pp hcs, roleInv_afterSend D K kdf hR.role hcs _,
              by simp [GameState.afterSend, hepEq],
              by rw [hstEq]; cases hst1 : (s₂.st P).1 <;> cases hst2 : (s₂.st P).2 <;>
                simp [GameState.afterSend, hybridCkaScheme, dhScheme, hst1, hst2],
              hR.bEq1, hR.bEq2, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro Q
              by_cases hQP : Q = P
              · subst hQP; simp [GameState.afterSend, hybridCkaScheme]
              · simp [GameState.afterSend, Function.update_of_ne hQP, hkemEq Q]
            · intro Q hnotQ
              by_cases hQP : Q = P
              · subst hQP
                have hhid : isHiddenDhParty tStar
                    (Function.update s₂.epoch Q (s₂.epoch Q + 1)) Q = true := by
                  simp [isHiddenDhParty, ← hPR, heq]
                simp only [GameState.afterSend] at hnotQ
                exact absurd hnotQ (by rw [hhid]; decide)
              · simp only [GameState.afterSend, Function.update_of_ne hQP] at hnotQ ⊢
                exact hR.dhEqOfNotHid Q (by simpa [isHiddenDhParty, Function.update_of_ne hQP] using hnotQ)
            · intro _ heR' _
              rw [← hPR] at heR'; simp [GameState.afterSend] at heR'; omega
            · intro _ heS' heR'
              rw [← hPR] at heR'; simp [GameState.afterSend] at heR'; omega
            · intro _ _ _
              refine ⟨_, rfl, ?_⟩
              cases hst1 : (s₂.st P).1 <;> simp [hybridCkaScheme, dhScheme, hst1]
            · intro heS'
              simp only [GameState.afterSend, Function.update_of_ne (Ne.symm (hPR ▸ hS_ne_R.symm))] at heS'
              omega
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, hstEq]
            refine EvalDistEq.bind_right _ fun r => hk _ _ _ ?_
            have hnePred : s₂.epoch P + 1 ≠ tStar - 1 := by
              intro heq; have : 2 ≤ tStar := by omega
              simp [this, heq] at h2
            have hneT : s₂.epoch P + 1 ≠ tStar := by intro heq; simp [heq] at h1
            refine ⟨pingPongInv_afterSend hR.pp hcs, roleInv_afterSend D K kdf hR.role hcs _,
              by simp [GameState.afterSend, hepEq], by simp [GameState.afterSend],
              hR.bEq1, hR.bEq2, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro Q
              by_cases hQP : Q = P
              · subst hQP; simp [GameState.afterSend]
              · simp [GameState.afterSend, Function.update_of_ne hQP, hkemEq Q]
            · intro Q hnotQ
              by_cases hQP : Q = P
              · subst hQP; simp [GameState.afterSend]
              · simp only [GameState.afterSend, Function.update_of_ne hQP] at hnotQ ⊢
                exact hR.dhEqOfNotHid Q (by simpa [isHiddenDhParty, Function.update_of_ne hQP] using hnotQ)
            · intro ht2 heR' heS'
              by_cases hPR : P = (Party.senderOf tStar).other
              · subst hPR
                simp only [GameState.afterSend, Function.update_self,
                  Function.update_of_ne hS_ne_R] at heR' heS'
                have : s₂.epoch (Party.senderOf tStar).other.other = s₂.epoch (Party.senderOf tStar) := by simp
                omega
              · have hPS : P = Party.senderOf tStar := by
                  cases P <;> cases hS : Party.senderOf tStar <;> simp_all
                subst hPS
                simp only [GameState.afterSend, Function.update_self,
                  Function.update_of_ne (Ne.symm hS_ne_R)] at heR' heS'
                omega
            · intro ht3 heS' heR'
              by_cases hPS : P = Party.senderOf tStar
              · subst hPS
                refine ⟨_, rfl, ?_⟩
                cases hst1 : (s₂.st (Party.senderOf tStar)).1 <;> simp [hybridCkaScheme, dhScheme, hst1]
              · have hPR : P = (Party.senderOf tStar).other := by
                  cases P <;> cases hS : Party.senderOf tStar <;> simp_all
                subst hPR
                simp only [GameState.afterSend, Function.update_self,
                  Function.update_of_ne hS_ne_R] at heS' heR'
                have : s₂.epoch (Party.senderOf tStar).other.other = s₂.epoch (Party.senderOf tStar) := by simp
                omega
            · intro ht2 heR' heS'
              by_cases hPR : P = (Party.senderOf tStar).other
              · subst hPR; simp [GameState.afterSend] at heR'; exact absurd heR' hnePred
              · have hPS : P = Party.senderOf tStar := by
                  cases P <;> cases hS : Party.senderOf tStar <;> simp_all
                subst hPS
                simp only [GameState.afterSend, Function.update_self,
                  Function.update_of_ne (Ne.symm hS_ne_R)] at heR' heS'
                omega
            · intro heS'
              by_cases hPS : P = Party.senderOf tStar
              · subst hPS; simp [GameState.afterSend] at heS'; exact absurd heS' hnePred
              · simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hPS)] at heS' ⊢
                exact hR.aPubAtSender heS'
      · simp only [redDhDdhImpl, ckaEagerABImpl, CryptoGames.CKA.sendWithAdversaryCoinsImpl,
          QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
          pure_bind, hcanSendEq, hepEq]
        by_cases h1 : (!(s₂.canSend P) || !decide (s₂.epoch P + 1 + 2 ≤ tStar)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
          exact hk none (s₁, lastX) s₂ hR
        · have hcs : s₂.canSend P = true := by cases h : s₂.canSend P <;> simp_all
          have hle : s₂.epoch P + 1 + 2 ≤ tStar := by by_contra h; simp [h] at h1
          have hcsEq : s₂.epoch P = s₂.epoch P.other :=
            ((by simpa [GameState.canSend] using hcs : _ ∧ _)).1
          have hstEq : s₁.st P = s₂.st P :=
            dhRedRel_st_eq_of_not_hid hR (not_isHiddenDhParty_of_canSend ht hcs)
          simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, hstEq]
          refine hk _ _ _ ?_
          refine ⟨pingPongInv_afterSend hR.pp hcs, roleInv_afterSend D K kdf hR.role hcs _,
            by simp [GameState.afterSend, hepEq], by simp [GameState.afterSend],
            hR.bEq1, hR.bEq2, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro Q
            by_cases hQP : Q = P
            · subst hQP; simp [GameState.afterSend]
            · simp [GameState.afterSend, Function.update_of_ne hQP, hkemEq Q]
          · intro Q hnotQ
            by_cases hQP : Q = P
            · subst hQP; simp [GameState.afterSend]
            · simp only [GameState.afterSend, Function.update_of_ne hQP] at hnotQ ⊢
              exact hR.dhEqOfNotHid Q (by simpa [isHiddenDhParty, Function.update_of_ne hQP] using hnotQ)
          · intro ht2 heR' heS'
            by_cases hPR : P = (Party.senderOf tStar).other
            · subst hPR
              simp only [GameState.afterSend, Function.update_self,
                Function.update_of_ne hS_ne_R] at heR' heS'
              have : s₂.epoch (Party.senderOf tStar).other.other = s₂.epoch (Party.senderOf tStar) := by simp
              omega
            · have hPS : P = Party.senderOf tStar := by
                cases P <;> cases hS : Party.senderOf tStar <;> simp_all
              subst hPS
              simp only [GameState.afterSend, Function.update_self,
                Function.update_of_ne (Ne.symm hS_ne_R)] at heR' heS'
              omega
          · intro ht3 heS' heR'
            by_cases hPS : P = Party.senderOf tStar
            · subst hPS
              refine ⟨_, rfl, ?_⟩
              cases hst1 : (s₂.st (Party.senderOf tStar)).1 <;> simp [hybridCkaScheme, dhScheme, hst1]
            · have hPR : P = (Party.senderOf tStar).other := by
                cases P <;> cases hS : Party.senderOf tStar <;> simp_all
              subst hPR
              simp only [GameState.afterSend, Function.update_self,
                Function.update_of_ne hS_ne_R] at heS' heR'
              have : s₂.epoch (Party.senderOf tStar).other.other = s₂.epoch (Party.senderOf tStar) := by simp
              omega
          · intro ht2 heR' _
            by_cases hPR : P = (Party.senderOf tStar).other
            · subst hPR; simp [GameState.afterSend] at heR'; omega
            · have hPS : P = Party.senderOf tStar := by
                cases P <;> cases hS : Party.senderOf tStar <;> simp_all
              subst hPS
              simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hS_ne_R)] at heR'
              omega
          · intro heS'
            by_cases hPS : P = Party.senderOf tStar
            · subst hPS; simp [GameState.afterSend] at heS'; omega
            · simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hPS)] at heS' ⊢
              exact hR.aPubAtSender heS'
      · simp only [redDhDdhImpl, ckaEagerABImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hcanSendEq, hepEq]
        by_cases h1 : (!(s₂.canSend P) || s₂.epoch P + 1 != tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
          exact hk none (s₁, lastX) s₂ hR
        · have hcs : s₂.canSend P = true := by cases h : s₂.canSend P <;> simp_all
          have heq : s₂.epoch P + 1 = tStar := by
            have hne : (s₂.epoch P + 1 != tStar) = false := by
              cases h : (s₂.epoch P + 1 != tStar) <;> simp_all
            simpa [bne_iff_ne] using hne
          have hPS : P = Party.senderOf tStar := by
            have hsends : P.sendsIn (s₂.epoch P + 1) = true :=
              ((by simpa [GameState.canSend] using hcs : _ ∧ _)).2
            rw [heq] at hsends
            exact (party_sendsIn_iff_eq_senderOf P tStar).mp hsends
          have hApub : (s₂.st P).1 = .pub (D.dh aSc D.base) :=
            hPS ▸ hR.aPubAtSender (by rw [← hPS]; omega)
          have hkem : (s₁.st P).2 = (s₂.st P).2 := hR.kemEq P
          simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, hkem, hApub, dhScheme, hck]
          refine EvalDistEq.bind_right _ fun seed => EvalDistEq.bind_right _ fun m => ?_
          refine hk _ _ _ ?_
          have hrole : RoleInv
              (Function.update s₂.st P (.exp bSc, .dk (mlkemKeyGen K seed).2))
              (Function.update s₂.epoch P (s₂.epoch P + 1)) := by
            have hr := roleInv_afterSend D K kdf hR.role hcs (bSc, (seed, m))
            simpa [hybridCkaScheme, dhScheme, hApub] using hr
          refine ⟨pingPongInv_afterSend hR.pp hcs, hrole,
            by simp [GameState.afterSend, hepEq], by simp [GameState.afterSend],
            hR.bEq1, hR.bEq2, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro Q
            by_cases hQP : Q = P
            · subst hQP; simp [GameState.afterSend]
            · simp [GameState.afterSend, Function.update_of_ne hQP, hkemEq Q]
          · intro Q hnotQ
            by_cases hQP : Q = P
            · subst hQP
              have hhid : isHiddenDhParty tStar
                  (Function.update s₂.epoch Q (s₂.epoch Q + 1)) Q = true := by
                simp [isHiddenDhParty, ← hPS, heq]
              simp only [GameState.afterSend] at hnotQ
              exact absurd hnotQ (by rw [hhid]; decide)
            · simp only [GameState.afterSend, Function.update_of_ne hQP] at hnotQ ⊢
              exact hR.dhEqOfNotHid Q (by simpa [isHiddenDhParty, Function.update_of_ne hQP] using hnotQ)
          · intro _ _ heS'
            rw [← hPS] at heS'; simp [GameState.afterSend] at heS'; omega
          · intro _ heS' _
            rw [← hPS] at heS'; simp [GameState.afterSend] at heS'; omega
          · intro _ _ heS'
            rw [← hPS] at heS'; simp [GameState.afterSend] at heS'; omega
          · intro heS'
            rw [← hPS] at heS'; simp [GameState.afterSend] at heS'; omega
      · simp only [redDhDdhImpl, ckaEagerABImpl, CryptoGames.CKA.receiveImpl,
          QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
          pure_bind, hcanRecvEq, hlmEq]
        cases hcr : s₂.canReceive P
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
          exact hk none (s₁, lastX) s₂ hR
        · cases hm : s₂.lastMsg
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
            exact hk none (s₁, lastX) s₂ hR
          · rename_i T
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_set, StateT.run_pure, pure_bind]
            refine hk (some ()) _ _ ?_
            have hcrEq : s₂.epoch P.other = s₂.epoch P + 1 := by
              simpa [GameState.canReceive] using hcr
            have hnotHid' := not_isHiddenDhParty_afterReceive hR.pp ht hcr
            refine ⟨pingPongInv_afterReceive hR.pp hcr,
              roleInv_afterReceive D K kdf hR.pp hR.role hcr T,
              by simp [GameState.afterReceive, hepEq],
              by simp [GameState.afterReceive, hlmEq], hR.bEq1, hR.bEq2,
              ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro Q
              by_cases hQP : Q = P
              · subst hQP; simp [GameState.afterReceive, hybridCkaScheme]
              · simp [GameState.afterReceive, Function.update_of_ne hQP, hkemEq Q]
            · intro Q hnotQ
              by_cases hQP : Q = P
              · subst hQP
                simp only [GameState.afterReceive, Function.update_self, hybridCkaScheme, dhScheme]
                cases (s₁.st Q).1 <;> cases (s₂.st Q).1 <;> rfl
              · simp only [GameState.afterReceive, Function.update_of_ne hQP] at hnotQ ⊢
                exact hR.dhEqOfNotHid Q (by simpa [isHiddenDhParty, Function.update_of_ne hQP] using hnotQ)
            · intro ht2 heR' heS'
              by_cases hPR : P = (Party.senderOf tStar).other
              · subst hPR
                simp only [GameState.afterReceive, Function.update_self,
                  Function.update_of_ne hS_ne_R] at heR' heS' ⊢
                have ht3 : 3 ≤ tStar := by omega
                obtain ⟨T', hT', hdh'⟩ := hR.preAPubInTransit ht3 heS' (by omega)
                rw [hm] at hT'
                have hTeq : T' = T := Option.some.inj hT'.symm
                simp only [hybridCkaScheme, dhScheme]
                cases (s₂.st (Party.senderOf tStar).other).1 <;> simp [← hTeq, hdh']
              · have hPS : P = Party.senderOf tStar := by
                  cases P <;> cases hS : Party.senderOf tStar <;> simp_all
                subst hPS
                simp only [GameState.afterReceive, Function.update_self,
                  Function.update_of_ne (Ne.symm hS_ne_R)] at heR' heS'
                have ht3 : 3 ≤ tStar := by omega
                have hns := not_sendsIn_of_canReceive hR.pp hcr
                rw [heS'] at hns
                exact absurd hns (by rw [senderOf_sendsIn_pred2 ht3]; decide)
            · intro ht3 heS' heR'
              by_cases hPR : P = (Party.senderOf tStar).other
              · subst hPR
                simp only [GameState.afterReceive, Function.update_self,
                  Function.update_of_ne hS_ne_R] at heR' heS'
                have : s₂.epoch (Party.senderOf tStar).other.other = s₂.epoch (Party.senderOf tStar) := by simp
                omega
              · have hPS : P = Party.senderOf tStar := by
                  cases P <;> cases hS : Party.senderOf tStar <;> simp_all
                subst hPS
                simp only [GameState.afterReceive, Function.update_self,
                  Function.update_of_ne (Ne.symm hS_ne_R)] at heS' heR'
                omega
            · intro ht2 heR' heS'
              by_cases hPR : P = (Party.senderOf tStar).other
              · subst hPR
                simp only [GameState.afterReceive, Function.update_self] at heR'
                simp only [isHiddenDhParty, Function.update_self, heR', beq_self_eq_true,
                  Bool.and_true, Bool.true_or] at hnotHid'
                exact absurd hnotHid' (by decide)
              · have hPS : P = Party.senderOf tStar := by
                  cases P <;> cases hS : Party.senderOf tStar <;> simp_all
                subst hPS
                simp only [GameState.afterReceive, Function.update_self,
                  Function.update_of_ne (Ne.symm hS_ne_R)] at heR' heS'
                omega
            · intro heS'
              by_cases hPS : P = Party.senderOf tStar
              · subst hPS
                simp only [GameState.afterReceive, Function.update_self] at heS' ⊢
                have ht2 : 2 ≤ tStar := by omega
                have heR : s₂.epoch (Party.senderOf tStar).other = tStar - 1 := by omega
                obtain ⟨T', hT', hdh'⟩ := hR.aPubInTransit ht2 heR (by omega)
                rw [hm] at hT'
                have hTeq : T' = T := Option.some.inj hT'.symm
                simp only [hybridCkaScheme, dhScheme]
                cases (s₂.st (Party.senderOf tStar)).1 <;> simp [← hTeq, hdh']
              · simp only [GameState.afterReceive, Function.update_of_ne (Ne.symm hPS)] at heS' ⊢
                exact hR.aPubAtSender heS'
      · simp only [redDhDdhImpl, ckaEagerABImpl, CryptoGames.CKA.corrImpl,
          QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind, hallowEq, hfinEq]
        by_cases h1 : (s₂.allowCorr tStar || s₂.finished 1 tStar P) = true
        · have hstEq : s₁.st P = s₂.st P :=
            dhRedRel_st_eq_of_not_hid hR (not_isHiddenDhParty_of_corr ht h1)
          simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, hstEq]
          exact hk (some (s₂.st P)) (s₁, lastX) s₂ hR
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          exact hk none (s₁, lastX) s₂ hR
    by_cases h1 : tStar == 1
    · simp only [h1, ↓reduceIte, pure_bind]
      have hc := hcouple xDummy
      simp only [h1, ↓reduceIte] at hc
      exact hc
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine EvalDistEq.bind_right _ fun x₀ => ?_
      have hc := hcouple x₀
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc
      exact hc
  exact (EvalDistEq.bind_right _ hbody).trans
    (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _))

/-- Combined eager-`(aSc, bSc)` vs lazy equivalence for any `challKey` (`1 ≤ tStar`). -/
private theorem ckaEagerAB_branch_eq_lazy (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (challKey : Pt → MlKemSS → ProbComp CKey)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    (do
        let aSc ← ($ᵗ Sc : ProbComp Sc)
        let bSc ← ($ᵗ Sc : ProbComp Sc)
        let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
        let initK ← if tStar == 1 then pure (aSc, s₀) else do
          let x₀ ← ($ᵗ Sc : ProbComp Sc)
          pure (x₀, s₀)
        (simulateQ (ckaEagerABImpl D K kdf tStar challKey aSc bSc) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false)) =ᵈ
      ckaLazyCustomBranch D K kdf tStar challKey A := by
  unfold ckaLazyCustomBranch
  by_cases h1 : tStar = 1
  · subst h1
    have hEqImpl : ∀ aS bS,
        ckaEagerABImpl D K kdf 1 challKey aS bS = ckaEagerBImpl D K kdf 1 challKey bS := by
      intro aS bS
      funext t
      rcases t with _ | ((((P | _) | _) | _) | _)
      · rfl
      · apply StateT.ext; intro s
        simp only [ckaEagerABImpl, ckaEagerBImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases hc : (!(s.canSend P) || s.epoch P + 1 == 1) = true
        · simp only [hc, ↓reduceIte]
        · have h21 : decide (2 ≤ 1) = false := rfl
          simp only [hc, h21, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · rfl
      · rfl
      · rfl
      · rfl
    simp only [beq_self_eq_true, ↓reduceIte, pure_bind, hEqImpl]
    refine EvalDistEq.trans ?_
      ((evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed)).bind_left _).symm
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun aSc => ?_
    refine (evalDistEq_bind_swap _ _ _).trans ?_
    exact EvalDistEq.bind_right _ fun s₀ =>
      ckaEagerB_eq_lazy D K kdf 1 (le_refl 1) challKey A (aSc, s₀)
  · have ht2 : 2 ≤ tStar := by omega
    have hne1 : (tStar == 1) = false := by simp [h1]
    simp only [hne1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine EvalDistEq.trans ?_
      ((evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed)).bind_left _).symm
    simp only [bind_assoc, pure_bind]
    refine (EvalDistEq.bind_right _ fun aSc =>
      evalDistEq_bind_swap _ _ _).trans ?_
    refine (evalDistEq_bind_swap _ _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun s₀ =>
      EvalDistEq.bind_right _ fun aSc =>
        evalDistEq_bind_swap _ _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun s₀ =>
      evalDistEq_bind_swap _ _ _).trans ?_
    refine (evalDistEq_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun x₀ => EvalDistEq.bind_right _ fun s₀ => ?_
    refine (evalDistEq_bind_swap _ _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun bSc =>
      ckaEagerAB_eq_eagerB D K kdf tStar ht2 challKey A (x₀, s₀) bSc).trans ?_
    exact ckaEagerB_eq_lazy D K kdf tStar ht challKey A (x₀, s₀)

/-- Eager-`Z` vs lazy-`Z` equivalence for `ckaLazyCustomImpl` (replaces DH shared secret in
`chall` with uniform `Z ← $ᵗ Pt`). -/
private theorem ckaEagerZ_eq_lazy [SampleableType Pt] (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
    (k : HybridKey Sc) :
    (do
        let Z ← ($ᵗ Pt : ProbComp Pt)
        (simulateQ (ckaLazyCustomImpl D K kdf tStar (fun _ ss => pure (kdf Z ss))) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)) =ᵈ
      (simulateQ (ckaLazyCustomImpl D K kdf tStar
        (fun _ ss => do let Z ← ($ᵗ Pt : ProbComp Pt); pure (kdf Z ss))) A).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false) := by
  refine eager_eq_lazy_single_use
    (ckaLazyCustomImpl D K kdf tStar
      (fun _ ss => do let Z ← ($ᵗ Pt : ProbComp Pt); pure (kdf Z ss)))
    (fun Z => ckaLazyCustomImpl D K kdf tStar (fun _ ss => pure (kdf Z ss)))
    (usedCkaEpochGe tStar)
    (fun Z t s hu => ?_) (fun t s hu => ?_) A _
    (by unfold usedCkaEpochGe CryptoGames.CKA.initState; simp; omega)
  · have hge : tStar ≤ max (s.epoch .A) (s.epoch .B) := by simpa [usedCkaEpochGe] using hu
    rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · refine ⟨by simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inl] at hz
      rw [mem_support_liftTarget_ofLift_run hz]; exact hu
    · refine ⟨by simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl],
        fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact cka_usedEpochGe_send hge hz
    · refine ⟨by simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl],
        fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact (cka_usedEpochGe_sendAdv (le_refl tStar) hz).1 hge
    · have href : (!(s.canSend P) || s.epoch P + 1 != tStar) = true := by
        cases hcs : s.canSend P
        · simp
        · have hm := epoch_eq_max_of_canSend hcs; simp only [Bool.not_true, Bool.false_or, bne_iff_ne]; omega
      refine ⟨by simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind, href, ↓reduceIte], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind, href, ↓reduceIte, StateT.run_pure,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact hu
    · refine ⟨by simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl],
        fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact (cka_usedEpochGe_recv hz).1 hge
    · refine ⟨by simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr] at hz
      rw [cka_usedEpochGe_corr hz]; exact hu
  · have hlt : max (s.epoch .A) (s.epoch .B) < tStar := by
      have : ¬(tStar ≤ max (s.epoch .A) (s.epoch .B)) := by simpa [usedCkaEpochGe] using hu
      omega
    rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
    · left; intro _; refine ⟨by simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inl] at hz
      rw [mem_support_liftTarget_ofLift_run hz]; exact hu
    · left; intro _; refine ⟨by simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact cka_usedEpochGe_send_lt hlt hz
    · left; intro _; refine ⟨by simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact (cka_usedEpochGe_sendAdv (le_refl tStar) hz).2 hlt (by omega)
    · by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
      · left; intro Z
        refine ⟨by simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte], fun z hz => ?_⟩
        simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte, StateT.run_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · right
        have heq : s.epoch P + 1 = tStar := by
          have hne : (s.epoch P + 1 != tStar) = false := by
            cases h : (s.epoch P + 1 != tStar) <;> simp_all
          simpa [bne_iff_ne] using hne
        refine ⟨?_, fun Z z hz => ?_⟩
        · simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true, ↓reduceIte,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc]
          exact evalDistEq_bind_swap _ _ _
        · simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true, ↓reduceIte,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          unfold usedCkaEpochGe GameState.afterSend
          dsimp only
          have hge := max_update_self_ge (epoch := s.epoch) (P := P) (n := s.epoch P + 1)
          simp; omega
    · left; intro _; refine ⟨by simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      exact (cka_usedEpochGe_recv hz).2 hlt
    · left; intro _; refine ⟨by simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr], fun z hz => ?_⟩
      simp only [ckaLazyCustomImpl, QueryImpl.add_apply_inr] at hz
      rw [cka_usedEpochGe_corr hz]; exact hu

/-- Classical Hop 1 (`G_1` vs `G_0`): exact equality with `dhDdhAdvantage D (redDhDdh ...)`. -/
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
    refine (EvalDistEq.bind_right _ fun aSc => EvalDistEq.bind_right _ fun bSc =>
      redDhDdh_eq_eagerAB D hD K kdf tStar ht A aSc bSc (D.dh bSc (D.dh aSc D.base))
        (fun dh ss => pure (kdf dh ss)) (fun _ => rfl)).trans ?_
    exact ckaEagerAB_branch_eq_lazy D K kdf tStar ht (fun dh ss => pure (kdf dh ss)) A
  have hTrue : dhDdhBranch D true (redDhDdh D K kdf tStar A) =ᵈ
      ckaLazyCustomBranch D K kdf tStar
        (fun _ ss => do let Z ← ($ᵗ Pt : ProbComp Pt); pure (kdf Z ss)) A := by
    unfold dhDdhBranch
    simp only [↓reduceIte]
    have h1 : (do
        let aSc ← ($ᵗ Sc : ProbComp Sc)
        let bSc ← ($ᵗ Sc : ProbComp Sc)
        let Z ← ($ᵗ Pt : ProbComp Pt)
        redDhDdh D K kdf tStar A (D.dh aSc D.base) (D.dh bSc D.base) Z) =ᵈ
      (do
        let Z ← ($ᵗ Pt : ProbComp Pt)
        let aSc ← ($ᵗ Sc : ProbComp Sc)
        let bSc ← ($ᵗ Sc : ProbComp Sc)
        let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
        let initK ← if tStar == 1 then pure (aSc, s₀) else do
          let x₀ ← ($ᵗ Sc : ProbComp Sc)
          pure (x₀, s₀)
        (simulateQ (ckaEagerABImpl D K kdf tStar (fun _ ss => pure (kdf Z ss)) aSc bSc) A).run'
          (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false)) := by
      refine (EvalDistEq.bind_right _ fun aSc => EvalDistEq.bind_right _ fun bSc =>
        EvalDistEq.bind_right _ fun Z =>
          redDhDdh_eq_eagerAB D hD K kdf tStar ht A aSc bSc Z (fun _ ss => pure (kdf Z ss))
            (fun _ => rfl)).trans ?_
      refine (EvalDistEq.bind_right _ fun aSc => evalDistEq_bind_swap _ _ _).trans ?_
      exact evalDistEq_bind_swap _ _ _
    refine h1.trans ?_
    refine (EvalDistEq.bind_right _ fun Z =>
      ckaEagerAB_branch_eq_lazy D K kdf tStar ht (fun _ ss => pure (kdf Z ss)) A).trans ?_
    unfold ckaLazyCustomBranch
    refine (evalDistEq_bind_swap _ _ _).trans ?_
    exact EvalDistEq.bind_right _ fun k => ckaEagerZ_eq_lazy D K kdf tStar ht A k
  rw [hTrue.evalDist_eq, hFalse.evalDist_eq]

/-- Classical Hop 2 (`G_2` vs `G_1`): exact equality with
`(classicalKdfPrf kdf).prfAdvantage (redClassicalKdfPrf ...)`. -/
private theorem classical_hop2_prf [SampleableType Pt] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    𝒟[ckaLazyCustomBranch D K kdf tStar (fun _ _ => ($ᵗ CKey : ProbComp CKey)) A].boolDist
      𝒟[ckaLazyCustomBranch D K kdf tStar
          (fun _ ss => do let Z ← ($ᵗ Pt : ProbComp Pt); pure (kdf Z ss)) A] =
      (classicalKdfPrf kdf).prfAdvantage (redClassicalKdfPrf D K kdf tStar A) := by
  rw [prfAdvantage_eq_boolDist]
  have hne0 : (tStar == 0) = false := by simp; omega
  let prfOuter : QueryImpl (unifSpec + MACScheme.prfSpec MlKemSS CKey)
      (StateT (MACScheme.PRFState Pt MlKemSS CKey) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (MACScheme.PRFState Pt MlKemSS CKey) ProbComp)
      + MACScheme.prfEval (classicalKdfPrf kdf)
  have hTrue : (classicalKdfPrf kdf).branch true (redClassicalKdfPrf D K kdf tStar A) =ᵈ
      ckaLazyCustomBranch D K kdf tStar (fun _ _ => ($ᵗ CKey : ProbComp CKey)) A := by
    unfold MACScheme.branch redClassicalKdfPrf ckaLazyCustomBranch
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind]
    have hbody : ∀ key : Pt,
        (do
          let r ← (simulateQ prfOuter
            (liftProbTo (S := MACScheme.prfSpec MlKemSS CKey)
              ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)))).run { key, b := true }
          Prod.fst <$> (simulateQ prfOuter
            ((simulateQ (redClassicalKdfPrfImpl D K kdf tStar) A).run'
              (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) r.1 false))).run r.2) =ᵈ
        (do
          let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
          (simulateQ (ckaLazyCustomImpl D K kdf tStar (fun _ _ => ($ᵗ CKey : ProbComp CKey))) A).run'
            (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)) := by
      intro key
      rw [simulateQ_stateT_liftProbTo]
      simp only [bind_map_left]
      refine EvalDistEq.bind_right _ fun k => ?_
      have hflat : Prod.fst <$> (simulateQ prfOuter
          ((simulateQ (redClassicalKdfPrfImpl D K kdf tStar) A).run'
            (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false))).run
            { key, b := true } =
          (simulateQ (prfOuter.mapStateTBase (redClassicalKdfPrfImpl D K kdf tStar)).flattenStateT A).run'
            (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, { key, b := true }) := by
        rw [QueryImpl.simulateQ_mapStateTBase_run']
        exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
      rw [hflat]
      let Inv : GameState (HybridState Sc Pt) (HybridMsg Pt) ×
          MACScheme.PRFState Pt MlKemSS CKey → Prop :=
        fun p => p.2.b = true ∧ (usedCkaEpochGe tStar p.1 = false → p.2.table = [])
      refine evalDistEq_simulateQ_run'_of_map _ _ Inv Prod.fst
        (fun t ⟨s, q⟩ hI => ?_) (fun t ⟨s, q⟩ hI => ?_) A ⟨rfl, fun _ => rfl⟩
      · rcases hI with ⟨hb, htab⟩
        dsimp only at hb htab
        rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            QueryImpl.add_apply_inl, liftM_stateT_run, simulateQ_bind, simulateQ_pure,
            simulateQ_query_apply, prfOuter, StateT.run_bind, map_bind,
            mem_support_bind_iff] at hz
          rcases hz with ⟨w, hw, rfl⟩
          have hw2 := mem_support_liftTarget_ofLift_run hw
          exact ⟨hw2 ▸ hb, fun hu => hw2 ▸ htab hu⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hb, htab⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, map_bind,
              map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨r, _, rfl⟩
            refine ⟨hb, fun hu' => htab ?_⟩
            have hlt' : max (Function.update s.epoch P (s.epoch P + 1) .A)
                (Function.update s.epoch P (s.epoch P + 1) .B) < tStar := by
              have : ¬(tStar ≤ max (Function.update s.epoch P (s.epoch P + 1) .A)
                  (Function.update s.epoch P (s.epoch P + 1) .B)) := by
                simpa [usedCkaEpochGe, GameState.afterSend] using hu'
              omega
            have hge_le : max (s.epoch .A) (s.epoch .B) ≤
                max (Function.update s.epoch P (s.epoch P + 1) .A)
                    (Function.update s.epoch P (s.epoch P + 1) .B) := by
              cases P <;> simp only [Function.update_self,
                Function.update_of_ne (by decide : Party.B ≠ Party.A),
                Function.update_of_ne (by decide : Party.A ≠ Party.B)] <;> omega
            unfold usedCkaEpochGe; simp; omega
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar)) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hb, htab⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
            rcases hz with rfl
            refine ⟨hb, fun hu' => htab ?_⟩
            have hlt' : max (Function.update s.epoch P (s.epoch P + 1) .A)
                (Function.update s.epoch P (s.epoch P + 1) .B) < tStar := by
              have : ¬(tStar ≤ max (Function.update s.epoch P (s.epoch P + 1) .A)
                  (Function.update s.epoch P (s.epoch P + 1) .B)) := by
                simpa [usedCkaEpochGe, GameState.afterSend] using hu'
              omega
            have hge_le : max (s.epoch .A) (s.epoch .B) ≤
                max (Function.update s.epoch P (s.epoch P + 1) .A)
                    (Function.update s.epoch P (s.epoch P + 1) .B) := by
              cases P <;> simp only [Function.update_self,
                Function.update_of_ne (by decide : Party.B ≠ Party.A),
                Function.update_of_ne (by decide : Party.A ≠ Party.B)] <;> omega
            unfold usedCkaEpochGe; simp; omega
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hb, htab⟩
          · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
            have heq : s.epoch P + 1 = tStar := by
              have hne : (s.epoch P + 1 != tStar) = false := by
                cases h : (s.epoch P + 1 != tStar) <;> simp_all
              simpa [bne_iff_ne] using hne
            have hm := epoch_eq_max_of_canSend hcs
            have hnotU : usedCkaEpochGe tStar s = false := by unfold usedCkaEpochGe; simp; omega
            have hnil : q.table = [] := htab hnotU
            simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left,
              MACScheme.evalQuery, simulateQ_query_apply, QueryImpl.add_apply_inr,
              MACScheme.prfEval, StateT.run_get, hb, hnil, List.lookup_nil, map_bind, map_pure,
              mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨r, _, I', _, rfl⟩
            refine ⟨rfl, fun hu' => ?_⟩
            have hge := max_update_self_ge (epoch := s.epoch) (P := P) (n := s.epoch P + 1)
            have : ¬(tStar ≤ max (Function.update s.epoch P (s.epoch P + 1) .A)
                (Function.update s.epoch P (s.epoch P + 1) .B)) := by
              simpa [usedCkaEpochGe, GameState.afterSend] using hu'
            omega
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          cases hcr : s.canReceive P
          · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hb, htab⟩
          · cases hm : s.lastMsg
            · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
                simulateQ_pure, map_pure, mem_support_pure_iff] at hz
              rcases hz with rfl; exact ⟨hb, htab⟩
            · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
                mem_support_pure_iff] at hz
              rcases hz with rfl
              refine ⟨hb, fun hu' => htab ?_⟩
              have hlt' : max (Function.update s.epoch P (s.epoch P + 1) .A)
                  (Function.update s.epoch P (s.epoch P + 1) .B) < tStar := by
                have : ¬(tStar ≤ max (Function.update s.epoch P (s.epoch P + 1) .A)
                    (Function.update s.epoch P (s.epoch P + 1) .B)) := by
                  simpa [usedCkaEpochGe, GameState.afterReceive] using hu'
                omega
              have hge_le : max (s.epoch .A) (s.epoch .B) ≤
                  max (Function.update s.epoch P (s.epoch P + 1) .A)
                      (Function.update s.epoch P (s.epoch P + 1) .B) := by
                cases P <;> simp only [Function.update_self,
                  Function.update_of_ne (by decide : Party.B ≠ Party.A),
                  Function.update_of_ne (by decide : Party.A ≠ Party.B)] <;> omega
              unfold usedCkaEpochGe; simp; omega
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind] at hz
          by_cases h1 : (s.allowCorr tStar || s.finished 1 tStar P) = true <;>
            simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, simulateQ_pure,
              map_pure, mem_support_pure_iff] at hz <;>
            rcases hz with rfl <;> exact ⟨hb, htab⟩
      · rcases hI with ⟨hb, htab⟩
        dsimp only at hb htab
        rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
        · simp [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            ckaLazyCustomImpl, prfOuter]
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            ckaLazyCustomImpl, CryptoGames.CKA.sendImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
          · simp [h1]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, map_bind,
              map_pure]
            exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            ckaLazyCustomImpl, CryptoGames.CKA.sendWithAdversaryCoinsImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar)) = true <;> simp [h1]
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
            StateT.run_get, pure_bind]
          by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
          · simp [h1]
          · have hcs : s.canSend P = true := by cases h : s.canSend P <;> simp_all
            have heq : s.epoch P + 1 = tStar := by
              have hne : (s.epoch P + 1 != tStar) = false := by
                cases h : (s.epoch P + 1 != tStar) <;> simp_all
              simpa [bne_iff_ne] using hne
            have hm := epoch_eq_max_of_canSend hcs
            have hnotU : usedCkaEpochGe tStar s = false := by unfold usedCkaEpochGe; simp; omega
            have hnil : q.table = [] := htab hnotU
            simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left,
              MACScheme.evalQuery, simulateQ_query_apply, QueryImpl.add_apply_inr,
              MACScheme.prfEval, StateT.run_get, hb, hnil, List.lookup_nil, map_bind, map_pure]
            refine EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun I' => ?_
            cases hst : (s.st P).2 <;> simp [hst, hybridCkaScheme]
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            ckaLazyCustomImpl, CryptoGames.CKA.receiveImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
          cases s.canReceive P <;> cases s.lastMsg <;> simp
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            ckaLazyCustomImpl, CryptoGames.CKA.corrImpl, QueryImpl.add_apply_inr, StateT.run_bind,
            StateT.run_get, pure_bind]
          by_cases h1 : (s.allowCorr tStar || s.finished 1 tStar P) = true <;> simp [h1]
    exact (EvalDistEq.bind_right _ hbody).trans
      (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _))
  have hFalse : (classicalKdfPrf kdf).branch false (redClassicalKdfPrf D K kdf tStar A) =ᵈ
      ckaLazyCustomBranch D K kdf tStar
        (fun _ ss => do let Z ← ($ᵗ Pt : ProbComp Pt); pure (kdf Z ss)) A := by
    unfold MACScheme.branch redClassicalKdfPrf ckaLazyCustomBranch
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind]
    have hstep1 : (do
        let key ← ($ᵗ Pt : ProbComp Pt)
        let r ← (simulateQ prfOuter
          (liftProbTo (S := MACScheme.prfSpec MlKemSS CKey)
            ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)))).run { key, b := false }
        Prod.fst <$> (simulateQ prfOuter
          ((simulateQ (redClassicalKdfPrfImpl D K kdf tStar) A).run'
            (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) r.1 false))).run r.2) =ᵈ
        (do
          let key ← ($ᵗ Pt : ProbComp Pt)
          let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
          (simulateQ (ckaLazyCustomImpl D K kdf tStar (fun _ ss => pure (kdf key ss))) A).run'
            (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)) := by
      refine EvalDistEq.bind_right _ fun key => ?_
      rw [simulateQ_stateT_liftProbTo]
      simp only [bind_map_left]
      refine EvalDistEq.bind_right _ fun k => ?_
      have hflat : Prod.fst <$> (simulateQ prfOuter
          ((simulateQ (redClassicalKdfPrfImpl D K kdf tStar) A).run'
            (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false))).run
            { key, b := false } =
          (simulateQ (prfOuter.mapStateTBase (redClassicalKdfPrfImpl D K kdf tStar)).flattenStateT A).run'
            (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false, { key, b := false }) := by
        rw [QueryImpl.simulateQ_mapStateTBase_run']
        exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
      rw [hflat]
      refine evalDistEq_simulateQ_run'_of_map _ _ (fun p => p.2.key = key ∧ p.2.b = false) Prod.fst
        (fun t ⟨s, q⟩ hI => ?_) (fun t ⟨s, q⟩ hI => ?_) A ⟨rfl, rfl⟩
      · rcases hI with ⟨hk, hb⟩
        dsimp only at hk hb
        rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            QueryImpl.add_apply_inl, liftM_stateT_run, simulateQ_bind, simulateQ_pure,
            simulateQ_query_apply, prfOuter, StateT.run_bind, map_bind,
            mem_support_bind_iff] at hz
          rcases hz with ⟨w, hw, rfl⟩
          have hw2 := mem_support_liftTarget_ofLift_run hw
          exact ⟨hw2 ▸ hk, hw2 ▸ hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hk, hb⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, map_bind,
              map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, rfl⟩; exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar)) = true <;>
            simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz <;>
            rcases hz with rfl <;> exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hk, hb⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left,
              MACScheme.evalQuery, simulateQ_query_apply, QueryImpl.add_apply_inr,
              MACScheme.prfEval, StateT.run_get, hb, map_bind, map_pure, mem_support_bind_iff,
              mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, rfl⟩; exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          cases hcr : s.canReceive P
          · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hk, hb⟩
          · cases hm : s.lastMsg <;> simp only [hcr, hm, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              simulateQ_pure, map_pure, mem_support_pure_iff] at hz <;>
              rcases hz with rfl <;> exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind] at hz
          by_cases h1 : (s.allowCorr tStar || s.finished 1 tStar P) = true <;>
            simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, simulateQ_pure,
              map_pure, mem_support_pure_iff] at hz <;>
            rcases hz with rfl <;> exact ⟨hk, hb⟩
      · rcases hI with ⟨hk, hb⟩
        dsimp only at hk hb
        rcases t with u | ((((P | ⟨P, r⟩) | P) | P) | P)
        · simp [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            ckaLazyCustomImpl, prfOuter]
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            ckaLazyCustomImpl, CryptoGames.CKA.sendImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.canSend P) || s.epoch P + 1 == tStar) = true
          · simp [h1]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, map_bind,
              map_pure]
            exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            ckaLazyCustomImpl, CryptoGames.CKA.sendWithAdversaryCoinsImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ tStar)) = true <;> simp [h1]
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            ckaLazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
            StateT.run_get, pure_bind]
          by_cases h1 : (!(s.canSend P) || s.epoch P + 1 != tStar) = true
          · simp [h1]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left,
              MACScheme.evalQuery, simulateQ_query_apply, QueryImpl.add_apply_inr,
              MACScheme.prfEval, StateT.run_get, classicalKdfPrf, hk, hb, map_bind, map_pure]
            refine EvalDistEq.bind_right _ fun r => ?_
            cases hst : (s.st P).2 <;> simp [hst, hybridCkaScheme]
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            ckaLazyCustomImpl, CryptoGames.CKA.receiveImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
          cases s.canReceive P <;> cases s.lastMsg <;> simp
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redClassicalKdfPrfImpl,
            ckaLazyCustomImpl, CryptoGames.CKA.corrImpl, QueryImpl.add_apply_inr, StateT.run_bind,
            StateT.run_get, pure_bind]
          by_cases h1 : (s.allowCorr tStar || s.finished 1 tStar P) = true <;> simp [h1]
    refine hstep1.trans ?_
    refine (evalDistEq_bind_swap _ _ _).trans ?_
    exact EvalDistEq.bind_right _ fun k => ckaEagerZ_eq_lazy D K kdf tStar ht A k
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
    rw [ckaAdvantage_eq_boolDist,
      ← (ckaLazyCustom_unif_eq D K kdf tStar A).evalDist_eq,
      ← (ckaLazyCustom_real_eq D K kdf tStar A).evalDist_eq]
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

private theorem liftCkaImpl_run {Sc Pt ι : Type} {S : OracleSpec ι}
    (impl : QueryImpl S (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp))
    (q : S.Domain) (s : RevealDhState Sc Pt) :
    (liftCkaImpl impl q).run s =
      (impl q).run s.base >>= fun z => pure (z.1, { s with base := z.2 }) := by
  simp [liftCkaImpl]

/-! ## 4. Multi-Epoch (`q_ep` Epochs) Hybrid Reductions and `min` Combinator -/

section MultiEpoch

variable {Sc Pt CKey : Type} [Zero Pt] [SampleableType Sc] [SampleableType CKey]

/-- Straight-line reduction from hybrid step `j → j + 1` of `multiEpochRevealDhGame` to
single-epoch `revealDhGame` at challenge epoch `tStar = j + 1`. -/
@[expose] def multiToSingleRevealDhImpl (q_ep j : ℕ) :
    QueryImpl (unifSpec + MultiEpochRevealDhSpec Sc Pt CKey)
      (StateT (Party → ℕ) (OracleComp (unifSpec + RevealDhSpec Sc Pt CKey)))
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
        CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)))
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

/-- Hybrid-step branch equivalence for `multiToSingleRevealDhRed`:
`b = false` reproduces hybrid `j`, and `b = true` reproduces hybrid `j + 1`. -/
private theorem revealDhBranch_multiToSingle_eq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (q_ep j : ℕ) (b : Bool)
    (A : MultiEpochRevealDhAdv Sc Pt CKey) :
    revealDhBranch D K kdf 1 (j + 1) b (multiToSingleRevealDhRed q_ep j A) =ᵈ
      multiEpochRevealDhHybrid D K kdf q_ep (if b then j + 1 else j) A := by
  unfold revealDhBranch multiToSingleRevealDhRed multiEpochRevealDhHybrid
  refine EvalDistEq.bind_right _ fun k => ?_
  let outer : QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey)
      (StateT (RevealDhState Sc Pt) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RevealDhState Sc Pt) ProbComp)
      + revealDhOracleImpl D K kdf 1 (j + 1)
  have hflat : (simulateQ outer
      ((simulateQ (multiToSingleRevealDhImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) q_ep j) A).run'
        (fun _ => 0))).run'
      { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b } =
      (simulateQ (outer.mapStateTBase
        (multiToSingleRevealDhImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) q_ep j)).flattenStateT A).run'
        (fun _ => 0, { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b }) := by
    rw [QueryImpl.simulateQ_mapStateTBase_run']
    exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
  rw [hflat]
  let Inv : (Party → ℕ) × RevealDhState Sc Pt → Prop :=
    fun p => p.1 = p.2.base.epoch ∧ p.2.base.b = b
  let φ : (Party → ℕ) × RevealDhState Sc Pt → GameState (HybridState Sc Pt) (HybridMsg Pt) :=
    fun p => { p.2.base with b := false }
  refine evalDistEq_simulateQ_run'_of_map _ _ Inv φ
    (fun t ⟨ep, s⟩ hI => ?_) (fun t ⟨ep, s⟩ hI => ?_) A ⟨rfl, rfl⟩
  · rcases hI with ⟨hep, hb⟩
    dsimp only at hep hb
    rcases t with u | ((P | P) | P)
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, StateT.run_bind, map_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨w, hw, rfl⟩
      have hw2 := mem_support_liftTarget_ofLift_run hw
      exact ⟨hw2 ▸ hep, hw2 ▸ hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases hq : decide (q_ep < ep P + 1) = true
      · simp only [hq, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · by_cases hle : ep P + 1 ≤ j
        · have hne : (s.base.epoch P + 1 == j + 1) = false := by
            simp only [beq_eq_false_iff_ne]; rw [← hep]; omega
          simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, StateT.run_bind, StateT.run_lift,
            simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
            StateT.run_get, pure_bind, hne, Bool.or_false] at hz
          cases hcs : s.base.canSend P
          · simp only [hcs, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind,
              simulateQ_pure, map_pure, mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hep, hb⟩
          · simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_lift, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_bind, simulateQ_pure, simulateQ_stateT_liftProbTo, bind_map_left,
              map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, _, _, rfl⟩
            exact ⟨by simp [GameState.afterSend, hep], hb⟩
        · by_cases heq : (ep P + 1 == j + 1) = true
          · have heq' : (s.base.epoch P + 1 != j + 1) = false := by
              rw [← hep]; simp only [bne_eq_false_iff_eq]; simpa using heq
            simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, heq, StateT.run_bind,
              StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
              QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl,
              revealDhChallImpl, StateT.run_get, pure_bind, heq', Bool.or_false] at hz
            cases hcs : s.base.canSend P
            · simp only [hcs, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind,
                simulateQ_pure, map_pure, mem_support_pure_iff] at hz
              rcases hz with rfl; exact ⟨hep, hb⟩
            · cases hb' : s.base.b <;>
                simp only [hcs, hb', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  StateT.run_bind, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind,
                  bind_assoc, simulateQ_pure, map_bind, map_pure,
                  mem_support_bind_iff, mem_support_pure_iff] at hz
              · rcases hz with ⟨_, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
              · rcases hz with ⟨_, _, _, _, rfl⟩; exact ⟨by simp [GameState.afterSend, hep], hb⟩
          · have hne : (s.base.epoch P + 1 == j + 1) = false := by rw [← hep]; exact Bool.eq_false_iff.mpr heq
            simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, heq, StateT.run_bind,
              StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outer,
              QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl, liftCkaImpl_run,
              CryptoGames.CKA.sendImpl, StateT.run_get, pure_bind, hne, Bool.or_false] at hz
            cases hcs : s.base.canSend P
            · simp only [hcs, Bool.not_false, ↓reduceIte, StateT.run_pure,
                pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
              rcases hz with rfl; exact ⟨hep, hb⟩
            · simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
                simulateQ_pure, map_bind, map_pure, mem_support_bind_iff,
                mem_support_pure_iff] at hz
              rcases hz with ⟨_, _, rfl⟩
              exact ⟨by simp [GameState.afterSend, hep], hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
        pure_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
        outer, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl] at hz
      cases hcr : s.base.canReceive P
      · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind,
          simulateQ_pure, map_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact ⟨hep, hb⟩
      · cases hm : s.base.lastMsg
        · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hep, hb⟩
        · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl
          exact ⟨by simp [GameState.afterReceive, hep], hb⟩
    · intro z hz
      simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind,
        simulateQ_pure, simulateQ_query_apply, outer, revealDhOracleImpl, revealDhExposureImpl,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact ⟨hep, hb⟩
  · rcases hI with ⟨hep, hb⟩
    dsimp only at hep hb
    rcases t with u | ((P | P) | P)
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, StateT.run_bind, map_bind, φ]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        multiEpochHybridImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
        StateT.run_get, pure_bind]
      have hcsEq : (φ (ep, s)).canSend P = s.base.canSend P := rfl
      have hepEq : (φ (ep, s)).epoch P = ep P := by simp [φ, hep]
      rw [hcsEq, hepEq]
      by_cases hq : decide (q_ep < ep P + 1) = true
      · simp only [hq, ↓reduceIte, Bool.or_true, StateT.run_pure, simulateQ_pure, map_pure, φ]
        exact EvalDistEq.rfl
      · by_cases hle : ep P + 1 ≤ j
        · have hne : (s.base.epoch P + 1 == j + 1) = false := by
            simp only [beq_eq_false_iff_ne]; rw [← hep]; omega
          have hleIf : ep P + 1 ≤ (if b then j + 1 else j) := by cases b <;> simp <;> omega
          simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, hleIf, Bool.or_false,
            StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
            simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_get,
            pure_bind, hne]
          cases hcs : s.base.canSend P
          · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
              map_pure, φ]
            exact EvalDistEq.rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_lift, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_bind, simulateQ_pure, simulateQ_stateT_liftProbTo, bind_map_left,
              map_bind, map_pure, φ, GameState.afterSend]
            exact EvalDistEq.rfl
        · by_cases heq : (ep P + 1 == j + 1) = true
          · have heqN : ep P + 1 = j + 1 := by simpa using heq
            have heq' : (s.base.epoch P + 1 != j + 1) = false := by
              rw [← hep]; simp only [bne_eq_false_iff_eq]; exact heqN
            simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, heq, Bool.or_false,
              StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
              simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              revealDhOracleImpl, revealDhChallImpl, StateT.run_get, pure_bind, heq', hb]
            cases hcs : s.base.canSend P
            · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
                map_pure, φ]
              exact EvalDistEq.rfl
            · cases b
              · have hnotLe : ¬(ep P + 1 ≤ j) := hle
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotLe, StateT.run_bind,
                  liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
                  simulateQ_pure, map_bind, map_pure, φ, GameState.afterSend]
                exact EvalDistEq.rfl
              · have hleS : ep P + 1 ≤ j + 1 := by omega
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hleS, StateT.run_bind,
                  liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
                  simulateQ_pure, map_bind, map_pure, φ, GameState.afterSend]
                exact EvalDistEq.rfl
          · have hne : (s.base.epoch P + 1 == j + 1) = false := by rw [← hep]; exact Bool.eq_false_iff.mpr heq
            have hneN : ep P + 1 ≠ j + 1 := by intro h; simp [h] at heq
            have hnotLe : ¬(ep P + 1 ≤ if b then j + 1 else j) := by cases b <;> simp <;> omega
            simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, heq, hnotLe, Bool.or_false,
              StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
              simulateQ_query_apply, outer, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_get,
              pure_bind, hne]
            cases hcs : s.base.canSend P
            · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
                map_pure, φ]
              exact EvalDistEq.rfl
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
                simulateQ_pure, map_bind, map_pure, φ, GameState.afterSend]
              exact EvalDistEq.rfl
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        multiEpochHybridImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
        StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl]
      have hcrEq : (φ (ep, s)).canReceive P = s.base.canReceive P := rfl
      have hmEq : (φ (ep, s)).lastMsg = s.base.lastMsg := rfl
      rw [hcrEq, hmEq]
      cases hcr : s.base.canReceive P
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
          map_pure, φ]
        exact EvalDistEq.rfl
      · cases hm : s.base.lastMsg
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
            simulateQ_pure, map_pure, φ]
          exact EvalDistEq.rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, simulateQ_pure, map_pure, φ, GameState.afterReceive]
          exact EvalDistEq.rfl
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, multiToSingleRevealDhImpl,
        multiEpochHybridImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, outer,
        revealDhOracleImpl, revealDhExposureImpl, StateT.run_lift, StateT.run_bind, StateT.run_get,
        StateT.run_pure, pure_bind, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
        map_pure, φ]
      exact EvalDistEq.rfl

/-- Lift compatibility: `liftToRevealDh (multiToSingleCkaRed q_ep j A)` equals
`multiToSingleRevealDhRed q_ep j (liftMultiToRevealDh A)` on the exact same branches. -/
private theorem ckaBranch_multiToSingle_eq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (q_ep j : ℕ) (b : Bool)
    (A : MultiEpochHybridAdv Pt CKey) :
    ckaBranch D K kdf (j + 1) b (multiToSingleCkaRed q_ep j A) =ᵈ
      multiEpochRevealDhHybrid D K kdf q_ep (if b then j + 1 else j) (liftMultiToRevealDh A) := by
  have h1 : ckaBranch D K kdf (j + 1) b (multiToSingleCkaRed q_ep j A) =ᵈ
      revealDhBranch D K kdf 1 (j + 1) b
        (multiToSingleRevealDhRed q_ep j (liftMultiToRevealDh A)) := by
    unfold ckaBranch revealDhBranch multiToSingleCkaRed multiToSingleRevealDhRed liftMultiToRevealDh
    refine EvalDistEq.bind_right _ fun k => ?_
    let S := CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey
    let outerCka : QueryImpl (unifSpec + S)
        (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp)
        + CryptoGames.CKA.oracleImpl (hybridCkaScheme D K kdf) 1 (j + 1)
    let outerRev : QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey)
        (StateT (RevealDhState Sc Pt) ProbComp) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RevealDhState Sc Pt) ProbComp)
        + revealDhOracleImpl D K kdf 1 (j + 1)
    let liftQ : QueryImpl (unifSpec + MultiEpochHybridSpec Pt CKey)
        (OracleComp (unifSpec + MultiEpochRevealDhSpec Sc Pt CKey)) :=
      fun q => match q with
        | .inl u => (query (spec := unifSpec + MultiEpochRevealDhSpec Sc Pt CKey) (.inl u) :
            OracleComp (unifSpec + MultiEpochRevealDhSpec Sc Pt CKey) _)
        | .inr c => (query (spec := unifSpec + MultiEpochRevealDhSpec Sc Pt CKey) (.inr (.inl c)) :
            OracleComp (unifSpec + MultiEpochRevealDhSpec Sc Pt CKey) _)
    let innerRev : QueryImpl (unifSpec + MultiEpochHybridSpec Pt CKey)
        (StateT (Party → ℕ) (OracleComp (unifSpec + RevealDhSpec Sc Pt CKey))) :=
      fun q => simulateQ (multiToSingleRevealDhImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) q_ep j)
        (liftQ q)
    have hflatL : (simulateQ outerCka
        ((simulateQ (multiToSingleCkaImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) q_ep j) A).run'
          (fun _ => 0))).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b) =
        (simulateQ (outerCka.mapStateTBase
          (multiToSingleCkaImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) q_ep j)).flattenStateT A).run'
          (fun _ => 0, CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b) := by
      rw [QueryImpl.simulateQ_mapStateTBase_run']
      exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
    have hflatR : (simulateQ outerRev
        ((simulateQ (multiToSingleRevealDhImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) q_ep j)
          (simulateQ liftQ A)).run' (fun _ => 0))).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b } =
        (simulateQ (outerRev.mapStateTBase innerRev).flattenStateT A).run'
          (fun _ => 0, { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b }) := by
      rw [simulateQ_simulateQ, QueryImpl.simulateQ_mapStateTBase_run']
      exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
    change (simulateQ outerCka
        ((simulateQ (multiToSingleCkaImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) q_ep j) A).run'
          (fun _ => 0))).run'
        (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b) =ᵈ
      (simulateQ outerRev
        ((simulateQ (multiToSingleRevealDhImpl (Sc := Sc) (Pt := Pt) (CKey := CKey) q_ep j)
          (simulateQ liftQ A)).run' (fun _ => 0))).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b }
    rw [hflatL, hflatR]
    let φ : ((Party → ℕ) × RevealDhState Sc Pt) →
        ((Party → ℕ) × GameState (HybridState Sc Pt) (HybridMsg Pt)) :=
      fun p => (p.1, p.2.base)
    refine (evalDistEq_simulateQ_run'_of_map _ _ (fun _ => True) φ
      (fun _ _ _ _ _ => trivial) (fun t ⟨ep, s⟩ _ => ?_) A
      (s := (fun _ => 0, { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b }))
      trivial).symm
    rcases t with u | (P | P)
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, innerRev, liftQ,
        simulateQ_query_apply, multiToSingleRevealDhImpl, multiToSingleCkaImpl,
        QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, simulateQ_pure, outerRev,
        outerCka, StateT.run_bind, map_bind]
      exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, innerRev, liftQ,
        simulateQ_query_apply, multiToSingleRevealDhImpl, multiToSingleCkaImpl,
        StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hq : decide (q_ep < ep P + 1) = true
      · simp only [hq, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · by_cases hle : ep P + 1 ≤ j
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, StateT.run_bind, StateT.run_lift,
            simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outerRev, outerCka,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl,
            CryptoGames.CKA.oracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_get,
            pure_bind]
          by_cases h1' : (!(s.base.canSend P) || s.base.epoch P + 1 == j + 1) = true
          · simp only [h1', ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
          · simp only [h1', Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
              simulateQ_bind, simulateQ_pure, simulateQ_stateT_liftProbTo, bind_map_left,
              map_bind, map_pure]
            exact EvalDistEq.rfl
        · by_cases heq : (ep P + 1 == j + 1) = true
          · simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, heq, StateT.run_bind,
              StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outerRev,
              outerCka, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl,
              revealDhChallImpl, CryptoGames.CKA.oracleImpl, CryptoGames.CKA.challImpl,
              StateT.run_get, pure_bind]
            by_cases h1' : (!(s.base.canSend P) || s.base.epoch P + 1 != j + 1) = true
            · simp only [h1', ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
              exact EvalDistEq.rfl
            · cases hb' : s.base.b <;>
                simp only [h1', Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                  liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
                  simulateQ_pure, map_bind, map_pure] <;>
                exact EvalDistEq.rfl
          · simp only [hq, Bool.false_eq_true, ↓reduceIte, hle, heq, StateT.run_bind,
              StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_query_apply, outerRev,
              outerCka, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl,
              CryptoGames.CKA.oracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_get,
              pure_bind]
            by_cases h1' : (!(s.base.canSend P) || s.base.epoch P + 1 == j + 1) = true
            · simp only [h1', ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
              exact EvalDistEq.rfl
            · simp only [h1', Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
                StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_pure,
                map_bind, map_pure]
              exact EvalDistEq.rfl
    · simp only [φ, QueryImpl.flattenStateT_mapStateTBase_apply_run, innerRev, liftQ,
        simulateQ_query_apply, multiToSingleRevealDhImpl, multiToSingleCkaImpl, StateT.run_bind,
        StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind, simulateQ_pure, outerRev,
        outerCka, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, revealDhOracleImpl,
        CryptoGames.CKA.oracleImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl]
      cases hcr : s.base.canReceive P
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
          map_pure]
        exact EvalDistEq.rfl
      · cases hm : s.base.lastMsg
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
            simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, simulateQ_pure, map_pure]
          exact EvalDistEq.rfl
  exact h1.trans (revealDhBranch_multiToSingle_eq D K kdf q_ep j b (liftMultiToRevealDh A))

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
      (revealDhBranch_multiToSingle_eq D K kdf q_ep j false A).evalDist_eq]
    simp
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
        Finset.sum_le_sum fun j hj => by
          have hlt : j < q_ep := Finset.mem_range.mp hj
          exact add_le_add_left (add_le_add (hCca j hlt) (hPrf j hlt)) _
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
           (redClassicalKdfPrf D K kdf (j + 1) (multiToSingleCkaRed q_ep j A))) := by
  unfold multiEpochHybridAdvantage
  rw [multiEpochRevealDhAdvantage_eq_boolDist]
  refine (boolDist_telescope
    (fun j => 𝒟[multiEpochRevealDhHybrid D K kdf q_ep j (liftMultiToRevealDh A)]) q_ep).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  have hstep : 𝒟[multiEpochRevealDhHybrid D K kdf q_ep (j + 1) (liftMultiToRevealDh A)].boolDist
      𝒟[multiEpochRevealDhHybrid D K kdf q_ep j (liftMultiToRevealDh A)] =
      CryptoGames.CKA.advantage (hybridCkaScheme D K kdf) 1 (j + 1)
        (multiToSingleCkaRed q_ep j A) := by
    rw [ckaAdvantage_eq_boolDist,
      (ckaBranch_multiToSingle_eq D K kdf q_ep j true A).evalDist_eq,
      (ckaBranch_multiToSingle_eq D K kdf q_ep j false A).evalDist_eq]
    simp
  rw [hstep]
  exact hybridCkaAdvantage_le_classical D hD K kdf (j + 1) (multiToSingleCkaRed q_ep j A)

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
           δ_mlkem) := by
  unfold multiEpochHybridAdvantage
  rw [multiEpochRevealDhAdvantage_eq_boolDist]
  refine (boolDist_telescope
    (fun j => 𝒟[multiEpochRevealDhHybrid D K kdf q_ep j (liftMultiToRevealDh A)]) q_ep).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  have hstep : 𝒟[multiEpochRevealDhHybrid D K kdf q_ep (j + 1) (liftMultiToRevealDh A)].boolDist
      𝒟[multiEpochRevealDhHybrid D K kdf q_ep j (liftMultiToRevealDh A)] =
      CryptoGames.CKA.advantage (hybridCkaScheme D K kdf) 1 (j + 1)
        (multiToSingleCkaRed q_ep j A) := by
    rw [ckaAdvantage_eq_boolDist,
      (ckaBranch_multiToSingle_eq D K kdf q_ep j true A).evalDist_eq,
      (ckaBranch_multiToSingle_eq D K kdf q_ep j false A).evalDist_eq]
    simp
  rw [hstep]
  exact hybridCkaAdvantage_le_min D hD K kdf δ_mlkem hCorr (j + 1) (multiToSingleCkaRed q_ep j A)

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
