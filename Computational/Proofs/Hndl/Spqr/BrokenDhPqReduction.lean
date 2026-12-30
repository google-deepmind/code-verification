/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Spqr.Defs
public import Computational.Proofs.Hndl.Spqr.SingleUseBase
import Computational.Proofs.GameHop.Rnd
import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# Broken-DH / Post-Quantum Branch Reduction for Hybrid `DH + ML-KEM-768` CKA

Proves the tight 3-hop standard-model reduction for the broken-DH (`revealDh` + active
`probeDecaps`) hybrid CKA game:

  `revealDhAdvantage D K kdf 1 tStar A`
    `≤ mlkemIndCcaAdvantage K (redMlKemCca D K kdf tStar A)`
    `+ (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf tStar A)`
    `+ δ_mlkem`
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.Spqr.BrokenDhPqReduction

open OracleSpec OracleComp
open scoped ENNReal
open MeasureTheory (Measure)
open CryptoGames (CKAScheme MACScheme Party)
open CryptoGames.CKA (DHFun GameState dhScheme)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (Bytes MlKem)
open Computational.Proofs.GameHop.Rnd (evalDistEq_uniformSample_prod)
open Computational.Proofs.Hndl.Spqr.Defs
  (MlKemSeed MlKemRand MlKemPk MlKemDk MlKemCt MlKemSS defaultMlKemCt defaultMlKemSS
   mlkemKeyGen mlkemEncaps mlkemEncapsTotal mlkemDecaps KemState
   HybridKey HybridState HybridCoins HybridMsg hybridCkaScheme
   signalSpqrHybridKdf signalSpqrChainOrderKdf
   mlkemDecapsSpec mlkemDecapsQuery MlKemIndCcaAdv mlkemIndCcaBranch mlkemIndCcaAdvantage
   mlkemIndCcaAdvantage_eq_boolDist spqrKdfPrf
   RevealDhSpec RevealDhAdversary RevealDhState isChallengeDkParty
   liftCkaImpl revealDhChallImpl revealDhExposureImpl revealDhProbeImpl revealDhOracleImpl
   revealDhBranch revealDhAdvantage revealDhAdvantage_eq_boolDist liftToRevealDh isProbeQuery)
open Computational.Proofs.Hndl.Spqr.SingleUseBase
  (boolDist_triangle_three boolDist_bind_le_of_good boolDist_bind_eq_of_bad_eq
   evalDistEq_simulateQ_run'_of_rel evalDistEq_simulateQ_run'_of_map eager_eq_lazy_single_use
   mlkemEncaps_none_prob_le_delta evalDistEq_uniformSample_hybridCoins
   party_sendsIn_iff_eq_senderOf party_other_sendsIn party_sendsIn_succ
   PingPongInv pingPongInv_init pingPongInv_afterSend pingPongInv_afterReceive
   not_sendsIn_of_canReceive RoleInv roleInv_init roleInv_afterSend roleInv_afterReceive
   simulateQ_simulateQ simulateQ_query_apply liftTarget_ofLift_map
   revealDhAdvantage_zero ckaAdvantage_eq_revealDhAdvantage_lift
   liftM_stateT_run liftTarget_ofLift_run mem_support_liftTarget_ofLift_run liftCkaImpl_run
   evalDistEq_bind_swap evalDistEq_bind_const_sample isQueryBoundP_query_bind
   simulateQ_run'_flatten
   epoch_eq_max_of_canSend epoch_other_le_max max_update_eq_of_le max_update_ge_of_ge
   max_update_self_ge senderOf_other_sendsIn_pred eq_senderOf_other_of_sendsIn_pred)

/-! ## 1. Shared Helpers and Lift Utilities -/

/-- All-zero placeholder 64-byte seed (never read when `tStar = 1`). -/
@[expose] def defaultMlKemSeed : MlKemSeed := List.Vector.replicate 64 0#8

/-- All-zero placeholder 2400-byte decapsulation key for `redMlKemCca`'s challenge-`dk*` slot. -/
@[expose] def defaultMlKemDk : MlKemDk := List.Vector.replicate 2400 0#8

/-- Lift a `ProbComp` into `OracleComp (unifSpec + S)` by forwarding uniform coins to `.inl`. -/
@[expose] def liftProbTo {ι : Type} {S : OracleSpec.{0, 0} ι} {α : Type} (p : ProbComp α) :
    OracleComp (unifSpec + S) α :=
  simulateQ (QueryImpl.mk fun u => query (spec := unifSpec + S) (.inl u)) p

private theorem simulateQ_ofLift_id {α : Type} (p : ProbComp α) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp) p = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u k ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    exact bind_congr fun r => ih r

private theorem simulateQ_liftProbTo {ι : Type} {S : OracleSpec.{0, 0} ι} {α : Type}
    (dec : QueryImpl S ProbComp) (p : ProbComp α) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + dec) (liftProbTo p) = p := by
  unfold liftProbTo
  rw [simulateQ_simulateQ]
  have hfun : (QueryImpl.mk fun q => simulateQ (QueryImpl.ofLift unifSpec ProbComp + dec)
      ((QueryImpl.mk fun u => query (spec := unifSpec + S) (.inl u)) q)) =
      QueryImpl.ofLift unifSpec ProbComp := by
    apply QueryImpl.ext
    intro q
    change simulateQ (QueryImpl.ofLift unifSpec ProbComp + dec) (query (spec := unifSpec + S) (.inl q)) = _
    rw [simulateQ_query_apply]
    rfl
  rw [hfun, simulateQ_ofLift_id]

theorem simulateQ_stateT_liftProbTo {ι σ : Type} {S : OracleSpec.{0, 0} ι} {α : Type}
    (dec : QueryImpl S (StateT σ ProbComp)) (p : ProbComp α) (s : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + dec)
      (liftProbTo p)).run s = (·, s) <$> p := by
  unfold liftProbTo
  rw [simulateQ_simulateQ]
  have hfun : (QueryImpl.mk fun q => simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + dec)
      ((QueryImpl.mk fun u => query (spec := unifSpec + S) (.inl u)) q)) =
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) := by
    apply QueryImpl.ext
    intro q
    change simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + dec)
      (query (spec := unifSpec + S) (.inl q)) = _
    rw [simulateQ_query_apply]
    rfl
  rw [hfun]
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u k ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq,
      StateT.run_bind, map_bind]
    change ((query (spec := unifSpec) u : ProbComp _) >>= fun a => pure (a, s)) >>=
        (fun p => (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp))
          (k p.1)).run p.2) = _
    simp only [bind_assoc, pure_bind]
    exact bind_congr fun r => ih r

theorem isQueryBoundP_liftProbTo_pred {ι : Type} {S : OracleSpec.{0, 0} ι} {α : Type}
    {p : (unifSpec + S).Domain → Prop} [DecidablePred p]
    (hp : ∀ u, ¬ p (.inl u)) (c : ProbComp α) (n : ℕ) :
    OracleComp.IsQueryBoundP (liftProbTo (S := S) c) p n := by
  unfold liftProbTo
  induction c using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u k ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    change OracleComp.IsQueryBoundP ((query (spec := unifSpec + S) (.inl u) :
      OracleComp (unifSpec + S) _) >>= fun r =>
      simulateQ (QueryImpl.mk fun u => query (spec := unifSpec + S) (.inl u)) (k r)) p n
    rw [isQueryBoundP_query_bind]
    exact ⟨Or.inl (hp u), fun r => by simp only [hp u, ↓reduceIte]; exact ih r⟩

theorem isQueryBoundP_liftProbTo {ι : Type} {S : OracleSpec.{0, 0} ι} {α : Type}
    (p : ProbComp α) (n : ℕ) :
    OracleComp.IsQueryBoundP (liftProbTo (S := S) p) (fun q => q.isRight) n :=
  isQueryBoundP_liftProbTo_pred (fun _ => by simp) p n

/-! ## 2. Explicit Straight-Line Reductions `redMlKemCca` and `redSpqrKdfPrf` -/

section Reductions

variable {Sc Pt CKey : Type} [Zero Pt] [SampleableType Sc]

/-- Stateful oracle handler for `redMlKemCca` (`1 ≤ tStar`), simulating all 7 oracles of
`RevealDhSpec` against the ML-KEM-768 IND-CCA oracle `mlkemDecapsSpec`. -/
@[expose] def redMlKemCcaImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (pkStar : MlKemPk) (ctStar : MlKemCt) (ssStar : MlKemSS) :
    QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) :=
  let cka := hybridCkaScheme D K kdf
  let liftU : QueryImpl unifSpec
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := QueryImpl.mk fun u =>
    liftM (query (spec := unifSpec + mlkemDecapsSpec) (.inl u) : OracleComp (unifSpec + mlkemDecapsSpec) _)
  let sendH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canSend P) || s.base.epoch P + 1 == tStar then return none
    if decide (2 ≤ tStar) && (s.base.epoch P + 1 == tStar - 1) then
      let x ← liftM (liftProbTo (S := mlkemDecapsSpec) ($ᵗ Sc : ProbComp Sc))
      let m ← liftM (liftProbTo (S := mlkemDecapsSpec) ($ᵗ MlKemRand : ProbComp MlKemRand))
      let dhOut := (dhScheme D).send (s.base.st P).1 x
      let kemOut := match (s.base.st P).2 with
        | .ek pk => mlkemEncapsTotal K pk m
        | .dk _ => (defaultMlKemCt, defaultMlKemSS)
      let st' : HybridState Sc Pt := (dhOut.1, .dk defaultMlKemDk)
      let T : HybridMsg Pt := (dhOut.2.1, pkStar, kemOut.1)
      let I : CKey := kdf dhOut.2.2 kemOut.2
      set ({ s with base := s.base.afterSend P st' T } : RevealDhState Sc Pt)
      return some (T, I)
    else
      let r ← liftM (liftProbTo (S := mlkemDecapsSpec) ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)))
      let out := cka.send (s.base.st P) r
      set ({ s with base := s.base.afterSend P out.1 out.2.1 } : RevealDhState Sc Pt)
      return some out.2
  let sendAdvH : QueryImpl ((Party × HybridCoins Sc) →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := QueryImpl.mk fun ⟨P, r⟩ => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar) then return none
    let out := cka.send (s.base.st P) r
    set ({ s with base := s.base.afterSend P out.1 out.2.1 } : RevealDhState Sc Pt)
    return some out.2
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canSend P) || s.base.epoch P + 1 != tStar then return none
    let x ← liftM (liftProbTo (S := mlkemDecapsSpec) ($ᵗ Sc : ProbComp Sc))
    let seedNext ← liftM (liftProbTo (S := mlkemDecapsSpec) ($ᵗ MlKemSeed : ProbComp MlKemSeed))
    let dhOut := (dhScheme D).send (s.base.st P).1 x
    let kpNext := mlkemKeyGen K seedNext
    let T : HybridMsg Pt := (dhOut.2.1, kpNext.1, ctStar)
    let I : CKey := kdf dhOut.2.2 ssStar
    set ({ base := s.base.afterSend P (dhOut.1, .dk kpNext.2) T, challCt := some ctStar } :
      RevealDhState Sc Pt)
    return some (T, I)
  let recvH : QueryImpl (Party →ₒ Option Unit)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canReceive P) then return none
    match s.base.lastMsg with
    | none => return none
    | some T =>
      set ({ s with base := s.base.afterReceive P (cka.receive (s.base.st P) T).1 } :
        RevealDhState Sc Pt)
      return some ()
  let corrH : QueryImpl (Party →ₒ Option (HybridState Sc Pt))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    if s.base.allowCorr tStar || s.base.finished 1 tStar P then
      return some (s.base.st P)
    else
      return none
  let revDhH : QueryImpl (Party →ₒ CryptoGames.CKA.DDH.State Sc Pt)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    return (s.base.st P).1
  let probeH : QueryImpl ((Party × HybridMsg Pt) →ₒ Option CKey)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := QueryImpl.mk fun ⟨P, T⟩ => do
    let s : RevealDhState Sc Pt ← get
    match (s.base.st P).2 with
    | .ek _ => return none
    | .dk _ =>
      if isChallengeDkParty tStar s.base.epoch P then
        match s.challCt with
        | none => return none
        | some ct =>
          if T.2.2 == ct then return none
          else
            let ssOpt ← liftM (mlkemDecapsQuery T.2.2)
            match ssOpt with
            | none => return none
            | some ss =>
              return some (kdf ((dhScheme D).receive (s.base.st P).1 T.1).2 ss)
      else
        return some (cka.receive (s.base.st P) T).2
  liftU + ((sendH + sendAdvH + challH + recvH + corrH) + revDhH + probeH)

/-- Explicit, straight-line, non-rewinding IND-CCA reduction against incremental ML-KEM-768
from a broken-DH (`revealDh` + `probeDecaps`) hybrid CKA adversary `A`. -/
@[expose] def redMlKemCca (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (A : RevealDhAdversary Sc Pt CKey) : MlKemIndCcaAdv := fun pkStar ctStar ssStar => do
  if tStar == 0 then
    return false
  else
    let x₀ ← liftProbTo (S := mlkemDecapsSpec) ($ᵗ Sc : ProbComp Sc)
    let initBase : GameState (HybridState Sc Pt) (HybridMsg Pt) ←
      if tStar == 1 then
        pure { st := fun P => match P with
                | .A => ((dhScheme D).initA x₀, .ek pkStar)
                | .B => ((dhScheme D).initB x₀, .dk defaultMlKemDk),
               b := false }
      else do
        let s₀ ← liftProbTo (S := mlkemDecapsSpec) ($ᵗ MlKemSeed : ProbComp MlKemSeed)
        pure (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) (x₀, s₀) false)
    (simulateQ (redMlKemCcaImpl D K kdf tStar pkStar ctStar ssStar) A).run' { base := initBase }

/-- Stateful oracle handler for `redSpqrKdfPrf`. -/
@[expose] def redSpqrKdfPrfImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) :
    QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) :=
  let cka := hybridCkaScheme D K kdf
  let liftU : QueryImpl unifSpec
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := QueryImpl.mk fun u =>
    liftM (query (spec := unifSpec + MACScheme.prfSpec Pt CKey) (.inl u) : OracleComp
      (unifSpec + MACScheme.prfSpec Pt CKey) _)
  let sendH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canSend P) || s.base.epoch P + 1 == tStar then return none
    let r ← liftM (liftProbTo (S := MACScheme.prfSpec Pt CKey)
      ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)))
    let out := cka.send (s.base.st P) r
    set ({ s with base := s.base.afterSend P out.1 out.2.1 } : RevealDhState Sc Pt)
    return some out.2
  let sendAdvH : QueryImpl ((Party × HybridCoins Sc) →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := QueryImpl.mk fun ⟨P, r⟩ => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar) then return none
    let out := cka.send (s.base.st P) r
    set ({ s with base := s.base.afterSend P out.1 out.2.1 } : RevealDhState Sc Pt)
    return some out.2
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canSend P) || s.base.epoch P + 1 != tStar then return none
    let r ← liftM (liftProbTo (S := MACScheme.prfSpec Pt CKey)
      ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)))
    let out := cka.send (s.base.st P) r
    let dhOut := (dhScheme D).send (s.base.st P).1 r.1
    set ({ base := s.base.afterSend P out.1 out.2.1, challCt := some out.2.1.2.2 } :
      RevealDhState Sc Pt)
    let I ← liftM (MACScheme.evalQuery (Input := Pt) (Tag := CKey) dhOut.2.2)
    return some (out.2.1, I)
  let recvH : QueryImpl (Party →ₒ Option Unit)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canReceive P) then return none
    match s.base.lastMsg with
    | none => return none
    | some T =>
      set ({ s with base := s.base.afterReceive P (cka.receive (s.base.st P) T).1 } :
        RevealDhState Sc Pt)
      return some ()
  let corrH : QueryImpl (Party →ₒ Option (HybridState Sc Pt))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    if s.base.allowCorr tStar || s.base.finished 1 tStar P then
      return some (s.base.st P)
    else
      return none
  let revDhH : QueryImpl (Party →ₒ CryptoGames.CKA.DDH.State Sc Pt)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    return (s.base.st P).1
  let probeH : QueryImpl ((Party × HybridMsg Pt) →ₒ Option CKey)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := QueryImpl.mk fun ⟨P, T⟩ => do
    let s : RevealDhState Sc Pt ← get
    match (s.base.st P).2 with
    | .ek _ => return none
    | .dk _ =>
      if isChallengeDkParty tStar s.base.epoch P then
        match s.challCt with
        | none => return none
        | some ctStar =>
          if T.2.2 == ctStar then return none
          else return some (cka.receive (s.base.st P) T).2
      else
        return some (cka.receive (s.base.st P) T).2
  liftU + ((sendH + sendAdvH + challH + recvH + corrH) + revDhH + probeH)

/-- Explicit, straight-line, non-rewinding `SpqrKdfPrf` reduction making at most `1` PRF query. -/
@[expose] def redSpqrKdfPrf (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (A : RevealDhAdversary Sc Pt CKey) : OracleComp (unifSpec + MACScheme.prfSpec Pt CKey) Bool := do
  if tStar == 0 then
    return false
  else
    let k ← liftProbTo (S := MACScheme.prfSpec Pt CKey) ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
    (simulateQ (redSpqrKdfPrfImpl D K kdf tStar) A).run'
      { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }

/-! ### Query-Bound Preservation Lemmas -/

private def usedEpochGe {Sc Pt : Type} (bound : ℕ) (s : RevealDhState Sc Pt) : Bool :=
  decide (bound ≤ max (s.base.epoch .A) (s.base.epoch .B))

private theorem usedEpochGe_upd_eq {epoch : Party → ℕ} {P : Party} {bound : ℕ}
    (hne : epoch P + 1 < bound ∨ bound ≤ max (epoch .A) (epoch .B)) :
    decide (bound ≤ max (Function.update epoch P (epoch P + 1) .A)
      (Function.update epoch P (epoch P + 1) .B)) = decide (bound ≤ max (epoch .A) (epoch .B)) := by
  by_cases hge : bound ≤ max (epoch .A) (epoch .B)
  · simp [hge, max_update_ge_of_ge hge (Nat.le_succ _)]
  · have hlt := max_update_eq_of_le (epoch := epoch) (P := P) (n := epoch P + 1) (b := bound)
      (by omega) (by omega)
    simp [hge, Nat.not_le.mpr hlt]

private theorem usedEpochGe_upd_false_imp {epoch : Party → ℕ} {P : Party} {bound : ℕ}
    (h : decide (bound ≤ max (Function.update epoch P (epoch P + 1) .A)
      (Function.update epoch P (epoch P + 1) .B)) = false) :
    decide (bound ≤ max (epoch .A) (epoch .B)) = false := by
  simp only [decide_eq_false_iff_not] at h ⊢
  intro hge
  exact h (max_update_ge_of_ge hge (Nat.le_succ _))

/-- `redMlKemCca` makes at most `q_probe` decapsulation queries whenever `A` makes at most
`q_probe` `probeDecaps` queries. -/
theorem redMlKemCca_decaps_query_bound (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar q_probe : ℕ) (A : RevealDhAdversary Sc Pt CKey)
    (hA : OracleComp.IsQueryBoundP A (isProbeQuery (Sc := Sc) (Pt := Pt) (CKey := CKey)) q_probe)
    (pkStar : MlKemPk) (ctStar : MlKemCt) (ssStar : MlKemSS) :
    OracleComp.IsQueryBoundP (redMlKemCca D K kdf tStar A pkStar ctStar ssStar)
      (fun q => q.isRight) q_probe := by
  unfold redMlKemCca
  by_cases h0 : tStar == 0
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hstep : ∀ (t : (unifSpec + RevealDhSpec Sc Pt CKey).Domain) (s : RevealDhState Sc Pt),
        OracleComp.IsQueryBoundP ((redMlKemCcaImpl D K kdf tStar pkStar ctStar ssStar t).run s)
          (fun q => q.isRight) (if isProbeQuery t then 1 else 0) := by
      intro t s
      rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inl, liftM_stateT_run]
        rw [isQueryBoundP_query_bind]
        exact ⟨Or.inl (by simp), fun _ => by simp⟩
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs <;> simp only [StateT.run_bind, liftM_stateT_run, StateT.run_set, StateT.run_pure,
          pure_bind, bind_assoc]
        · simp
        · exact (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := 0) fun _ _ =>
            (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := 0) fun _ _ =>
              by simp).mono (by omega)).mono (by omega)
        · exact (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := 0) fun _ _ =>
            by simp).mono (by omega)
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs <;> simp
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs
        · simp
        · simp only [StateT.run_bind, liftM_stateT_run, StateT.run_set, pure_bind, bind_assoc]
          exact (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := 0) fun _ _ =>
            (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := 0) fun _ _ =>
              by simp).mono (by omega)).mono (by omega)
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
        cases s.base.canReceive P <;> cases s.base.lastMsg <;> simp
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs <;> simp
      · simp [isProbeQuery, redMlKemCcaImpl]
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inr,
          StateT.run_bind, StateT.run_get, pure_bind]
        cases (s.base.st P).2 <;> simp
        split_ifs <;> try simp
        cases s.challCt <;> simp
        split_ifs
        · simp
        · simp only [StateT.run_bind, liftM_stateT_run, bind_assoc, pure_bind, mlkemDecapsQuery]
          rw [isQueryBoundP_query_bind]
          exact ⟨Or.inr (by omega), fun ssOpt => by cases ssOpt <;> simp⟩
    have hrun : ∀ s : RevealDhState Sc Pt,
        OracleComp.IsQueryBoundP
          ((simulateQ (redMlKemCcaImpl D K kdf tStar pkStar ctStar ssStar) A).run' s)
          (fun q => q.isRight) q_probe := fun s => by
      rw [StateT.run'_eq]
      exact (OracleComp.isQueryBoundP_map_iff _ _ _).mpr
        (OracleComp.IsQueryBoundP.simulateQ_run_StateT_of_step hA hstep s)
    exact (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := q_probe) fun x₀ _ => by
      split_ifs
      · simp only [pure_bind]
        exact hrun _
      · simp only [pure_bind]
        exact (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := q_probe) fun s₀ _ =>
          hrun _).mono (by omega)).mono (by omega)

omit [Zero Pt] [SampleableType Sc] in
/-- Lifting any passive `CKA.Adversary` to `RevealDhAdversary` makes `0` `probeDecaps` queries. -/
theorem liftToRevealDh_zero_probe_queries
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    OracleComp.IsQueryBoundP (liftToRevealDh A)
      (isProbeQuery (Sc := Sc) (Pt := Pt) (CKey := CKey)) 0 := by
  unfold liftToRevealDh
  induction A using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    cases t with
    | inl u =>
      change OracleComp.IsQueryBoundP (query (spec := unifSpec + RevealDhSpec Sc Pt CKey) (.inl u) >>= _) _ 0
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun r => by simpa [isProbeQuery] using ih r⟩
    | inr c =>
      change OracleComp.IsQueryBoundP
        (query (spec := unifSpec + RevealDhSpec Sc Pt CKey) (.inr (.inl (.inl c))) >>= _) _ 0
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun r => by simpa [isProbeQuery] using ih r⟩

/-- On any passive `CKA.Adversary`, `redMlKemCca` makes `0` decapsulation queries. -/
theorem redMlKemCca_lift_zero_decaps_queries (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
    (pkStar : MlKemPk) (ctStar : MlKemCt) (ssStar : MlKemSS) :
    OracleComp.IsQueryBoundP (redMlKemCca D K kdf tStar (liftToRevealDh A) pkStar ctStar ssStar)
      (fun q => q.isRight) 0 :=
  redMlKemCca_decaps_query_bound D K kdf tStar 0 (liftToRevealDh A)
    (liftToRevealDh_zero_probe_queries A) pkStar ctStar ssStar

/-- `redSpqrKdfPrf` makes at most `1` PRF query for EVERY `RevealDhAdversary A`. -/
theorem redSpqrKdfPrf_at_most_one_query (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (A : RevealDhAdversary Sc Pt CKey) :
    OracleComp.IsQueryBoundP (redSpqrKdfPrf D K kdf tStar A) (fun q => q.isRight) 1 := by
  unfold redSpqrKdfPrf
  by_cases h0 : tStar == 0
  · simp [h0]
  simp only [h0, Bool.false_eq_true, ↓reduceIte]; have htPos : 1 ≤ tStar := by
    simp at h0
    omega
  have haux : ∀ {α : Type} (oa : OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) α) (s : RevealDhState Sc Pt),
      OracleComp.IsQueryBoundP ((simulateQ (redSpqrKdfPrfImpl D K kdf tStar) oa).run s)
        (fun q => q.isRight) (if usedEpochGe tStar s then 0 else 1) := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro _
      simp
    | query_bind t k ih =>
      intro s; simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
      change OracleComp.IsQueryBoundP (((redSpqrKdfPrfImpl D K kdf tStar t).run s) >>= fun p =>
        (simulateQ (redSpqrKdfPrfImpl D K kdf tStar) (k p.1)).run p.2) _ _
      rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
      · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inl, liftM_stateT_run, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind]
        exact ⟨Or.inl (by simp), fun r => ih r s⟩
      · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
          StateT.run_get, pure_bind]
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
          have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
          have hne : s.base.epoch P + 1 ≠ tStar := by
            intro heq
            simp [heq] at h1
          have hmax := epoch_eq_max_of_canSend hcs
          exact (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0)
            (m := if usedEpochGe tStar s = true then 0 else 1) fun _ _ => by
              rw [← show usedEpochGe tStar { s with base := s.base.afterSend P _ _ } = usedEpochGe tStar s from
                usedEpochGe_upd_eq (by omega)]; exact ih _ _).mono (by omega)
      · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
          StateT.run_get, pure_bind]
        by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
          have hle : s.base.epoch P + 1 + 2 ≤ tStar := by
            by_contra hlt
            simp [hlt] at h1
          rw [← show usedEpochGe tStar { s with base := s.base.afterSend P _ _ } = usedEpochGe tStar s from
            usedEpochGe_upd_eq (by omega)]; exact ih _ _
      · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
          StateT.run_get, pure_bind]
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
          have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
          have hne : (s.base.epoch P + 1 != tStar) = false := by cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
          have heq : s.base.epoch P + 1 = tStar := by simpa [bne_iff_ne] using hne
          have hmax := epoch_eq_max_of_canSend hcs
          rw [show usedEpochGe tStar s = false by unfold usedEpochGe; simp; omega]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := 1) fun r _ => by
            change OracleComp.IsQueryBoundP
              ((query (spec := unifSpec + MACScheme.prfSpec Pt CKey) (.inr _) : OracleComp _ CKey) >>= _) _ 1
            rw [isQueryBoundP_query_bind]
            refine ⟨Or.inr (by omega), fun I => ?_⟩
            have hge := max_update_self_ge (epoch := s.base.epoch) (P := P) (n := s.base.epoch P + 1)
            have hih := ih (some (((hybridCkaScheme D K kdf).send (s.base.st P) r).2.1, I))
              { base :=
                s.base.afterSend P ((hybridCkaScheme D K kdf).send (s.base.st P) r).1
                  ((hybridCkaScheme D K kdf).send (s.base.st P) r).2.1,
                challCt := some ((hybridCkaScheme D K kdf).send (s.base.st P) r).2.1.2.2 }
            rwa [show usedEpochGe tStar { base := s.base.afterSend P _ _, challCt := some _ } = true by
              unfold usedEpochGe GameState.afterSend; simp only [decide_eq_true_eq]; omega] at hih).mono (by omega)
      · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
          StateT.run_get, pure_bind]
        cases hcr : s.base.canReceive P
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
        cases s.base.lastMsg
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind]
          have hcrEq : s.base.epoch P.other = s.base.epoch P + 1 := by simpa [GameState.canReceive] using hcr
          have hleOther := epoch_other_le_max (epoch := s.base.epoch) P
          rw [← show usedEpochGe tStar { s with base := s.base.afterReceive P _ } = usedEpochGe tStar s from
            usedEpochGe_upd_eq (by omega)]; exact ih _ _
      · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
          StateT.run_get, pure_bind]
        by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih (some (s.base.st P)) s
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none s
      · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
          StateT.run_get, StateT.run_pure, pure_bind]
        exact ih (s.base.st P).1 s
      · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind]
        cases (s.base.st P).2 with
        | ek _ =>
          simp only [StateT.run_pure, pure_bind]
          exact ih none s
        | dk _ =>
          by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
          · simp only [hch, ↓reduceIte]
            cases s.challCt with
            | none =>
              simp only [StateT.run_pure, pure_bind]
              exact ih none s
            | some ctStar =>
              by_cases hct : (T.2.2 == ctStar) = true
              · simp only [hct, ↓reduceIte, StateT.run_pure, pure_bind]
                exact ih none s
              · simp only [hct, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
                exact ih (some ((hybridCkaScheme D K kdf).receive (s.base.st P) T).2) s
          · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
            exact ih (some ((hybridCkaScheme D K kdf).receive (s.base.st P) T).2) s
  exact (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := 1) fun k _ => by
    change OracleComp.IsQueryBoundP (Prod.fst <$> (simulateQ (redSpqrKdfPrfImpl D K kdf tStar) A).run _) _ 1
    refine (OracleComp.isQueryBoundP_map_iff _ _ _).mpr ?_
    have h := haux A { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }
    rwa [show usedEpochGe tStar
      ({ base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false } : RevealDhState Sc Pt) = false by
      simp [usedEpochGe, CryptoGames.CKA.initState]; omega] at h).mono (by omega)

end Reductions

/-! ## 3. Parameterized Lazy vs Eager Challenge Games -/

section IntermediateGames

variable {Sc Pt CKey : Type} [Zero Pt] [SampleableType Sc]

/-- Generic `RevealDh` oracle builder parameterized by `sendH` and `challH`. -/
private def revealDhCustomImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ)
    (sendH challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) ProbComp)) :
    QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey) (StateT (RevealDhState Sc Pt) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RevealDhState Sc Pt) ProbComp)
  + ((sendH
      + liftCkaImpl (CryptoGames.CKA.sendWithAdversaryCoinsImpl cka tStar)
      + challH
      + liftCkaImpl (CryptoGames.CKA.receiveImpl cka)
      + liftCkaImpl (CryptoGames.CKA.corrImpl (State := HybridState Sc Pt) (Msg := HybridMsg Pt) 1 tStar))
    + (revealDhExposureImpl (Sc := Sc) (Pt := Pt))
    + revealDhProbeImpl D K kdf tStar)

private def lazyChallH (D : DHFun Sc Pt) (K : MlKem) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey) :
    QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey)) (StateT (RevealDhState Sc Pt) ProbComp) :=
  QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canSend P) || s.base.epoch P + 1 != tStar then return none
    let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let dhOut := (dhScheme D).send (s.base.st P).1 r.1
    let kpNext := mlkemKeyGen K r.2.1
    let kemOpt := match (s.base.st P).2 with
      | .ek pk => mlkemEncaps K pk r.2.2
      | .dk _ => none
    let ct := (kemOpt.getD (defaultMlKemCt, defaultMlKemSS)).1
    let T : HybridMsg Pt := (dhOut.2.1, kpNext.1, ct)
    set ({ base := s.base.afterSend P (dhOut.1, .dk kpNext.2) T, challCt := some ct } :
      RevealDhState Sc Pt)
    let I ← liftM (challKey dhOut.2.2 kemOpt)
    return some (T, I)

private def eagerChallH (D : DHFun Sc Pt) (K : MlKem) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey) (mStar : MlKemRand) :
    QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey)) (StateT (RevealDhState Sc Pt) ProbComp) :=
  QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canSend P) || s.base.epoch P + 1 != tStar then return none
    let x ← liftM ($ᵗ Sc : ProbComp Sc)
    let seedNext ← liftM ($ᵗ MlKemSeed : ProbComp MlKemSeed)
    let dhOut := (dhScheme D).send (s.base.st P).1 x
    let kpNext := mlkemKeyGen K seedNext
    let kemOpt := match (s.base.st P).2 with
      | .ek pk => mlkemEncaps K pk mStar
      | .dk _ => none
    let ct := (kemOpt.getD (defaultMlKemCt, defaultMlKemSS)).1
    let T : HybridMsg Pt := (dhOut.2.1, kpNext.1, ct)
    set ({ base := s.base.afterSend P (dhOut.1, .dk kpNext.2) T, challCt := some ct } :
      RevealDhState Sc Pt)
    let I ← liftM (challKey dhOut.2.2 kemOpt)
    return some (T, I)

private def eagerSendH (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (seedStar : MlKemSeed) :
    QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey)) (StateT (RevealDhState Sc Pt) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  QueryImpl.mk fun P => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canSend P) || s.base.epoch P + 1 == tStar then return none
    if decide (2 ≤ tStar) && (s.base.epoch P + 1 == tStar - 1) then
      let x ← liftM ($ᵗ Sc : ProbComp Sc)
      let m ← liftM ($ᵗ MlKemRand : ProbComp MlKemRand)
      let out := cka.send (s.base.st P) (x, (seedStar, m))
      set ({ s with base := s.base.afterSend P out.1 out.2.1 } : RevealDhState Sc Pt)
      return some out.2
    else
      let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
      let out := cka.send (s.base.st P) r
      set ({ s with base := s.base.afterSend P out.1 out.2.1 } : RevealDhState Sc Pt)
      return some out.2

private def lazyCustomImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey) :=
  revealDhCustomImpl D K kdf tStar
    (liftCkaImpl (CryptoGames.CKA.sendImpl (hybridCkaScheme D K kdf) tStar))
    (lazyChallH D K tStar challKey)

private def eagerMImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey) (mStar : MlKemRand) :=
  revealDhCustomImpl D K kdf tStar
    (liftCkaImpl (CryptoGames.CKA.sendImpl (hybridCkaScheme D K kdf) tStar))
    (eagerChallH D K tStar challKey mStar)

private def eagerBothImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (seedStar : MlKemSeed) (mStar : MlKemRand) :=
  revealDhCustomImpl D K kdf tStar (eagerSendH D K kdf tStar seedStar) (eagerChallH D K tStar challKey mStar)

private def lazyCustomBranch (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) : ProbComp Bool := do
  let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
  (simulateQ (lazyCustomImpl D K kdf tStar challKey) A).run'
    { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }

private def eagerInner (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) (seedStar : MlKemSeed) (mStar : MlKemRand) : ProbComp Bool := do
  let x₀ ← ($ᵗ Sc : ProbComp Sc)
  let initK ← if tStar == 1 then pure (x₀, seedStar) else do
    let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
    pure (x₀, s₀)
  (simulateQ (eagerBothImpl D K kdf tStar challKey seedStar mStar) A).run'
    { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false }

private def eagerCustomBranch (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) : ProbComp Bool := do
  let seedStar ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
  let mStar ← ($ᵗ MlKemRand : ProbComp MlKemRand)
  eagerInner D K kdf tStar challKey A seedStar mStar

private def challKeyReal (kdf : Pt → MlKemSS → CKey) :
    Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey :=
  fun dh opt => pure (kdf dh (opt.getD (defaultMlKemCt, defaultMlKemSS)).2)

private def challKeyRandOnSome (kdf : Pt → MlKemSS → CKey) :
    Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey :=
  fun dh opt => match opt with
    | some _ => do let ss' ← ($ᵗ MlKemSS : ProbComp MlKemSS); pure (kdf dh ss')
    | none => pure (kdf dh defaultMlKemSS)

private def challKeyRandAlways (kdf : Pt → MlKemSS → CKey) :
    Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey :=
  fun dh _ => do let ss' ← ($ᵗ MlKemSS : ProbComp MlKemSS); pure (kdf dh ss')

private def challKeyUnif [SampleableType CKey] :
    Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey :=
  fun _ _ => ($ᵗ CKey : ProbComp CKey)

/-- Unified equivalence `lazyCustomBranch (if b then unif else real) =ᵈ revealDhBranch ... b`. -/
private theorem lazyCustomBranch_eq_revealDh [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (b : Bool)
    (A : RevealDhAdversary Sc Pt CKey) :
    lazyCustomBranch D K kdf tStar (if b then challKeyUnif else challKeyReal kdf) A =ᵈ
      revealDhBranch D K kdf 1 tStar b A := by
  unfold lazyCustomBranch revealDhBranch
  refine EvalDistEq.bind_right _ fun k => ?_
  let φ : RevealDhState Sc Pt → RevealDhState Sc Pt := fun s => { s with base := { s.base with b := b } }
  refine evalDistEq_simulateQ_run'_of_map _ _ (fun _ => True) φ (fun _ _ _ _ _ => trivial) (fun t s _ => ?_) A trivial
  rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
  · exact liftTarget_ofLift_map φ u s
  · simp only [lazyCustomImpl, revealDhCustomImpl, revealDhOracleImpl, liftCkaImpl_run,
      CryptoGames.CKA.sendImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
      StateT.run_get, pure_bind]
    rw [show (φ s).base.canSend P = s.base.canSend P from rfl, show (φ s).base.epoch P = s.base.epoch P from rfl]
    split_ifs <;> simp [φ, GameState.afterSend]
  · simp only [lazyCustomImpl, revealDhCustomImpl, revealDhOracleImpl, liftCkaImpl_run,
      CryptoGames.CKA.sendWithAdversaryCoinsImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      StateT.run_bind, StateT.run_get, pure_bind]
    rw [show (φ s).base.canSend P = s.base.canSend P from rfl, show (φ s).base.epoch P = s.base.epoch P from rfl]
    split_ifs <;> simp [φ, GameState.afterSend]
  · simp only [lazyCustomImpl, revealDhCustomImpl, lazyChallH, revealDhOracleImpl, revealDhChallImpl,
      QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    rw [show (φ s).base.canSend P = s.base.canSend P from rfl, show (φ s).base.epoch P = s.base.epoch P from rfl]
    by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
    · simp [h1, φ]
    cases b <;> simp only [h1, Bool.false_eq_true, ↓reduceIte, challKeyReal, challKeyUnif,
      StateT.run_bind, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
      map_bind, map_pure, φ]
    · exact EvalDistEq.bind_right _ fun _ => by cases hst : (s.base.st P).2 <;> simp [hst,
                                                 hybridCkaScheme, mlkemEncapsTotal, GameState.afterSend]
    · exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
        by cases hst : (s.base.st P).2 <;> simp [hst, hybridCkaScheme, mlkemEncapsTotal, GameState.afterSend]
  · simp only [lazyCustomImpl, revealDhCustomImpl, revealDhOracleImpl, liftCkaImpl_run,
      CryptoGames.CKA.receiveImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
      StateT.run_get, pure_bind]
    rw [show (φ s).base.canReceive P = s.base.canReceive P from rfl, show (φ s).base.lastMsg = s.base.lastMsg from rfl]
    cases s.base.canReceive P <;> cases s.base.lastMsg <;> simp [φ, GameState.afterReceive]
  · simp only [lazyCustomImpl, revealDhCustomImpl, revealDhOracleImpl, liftCkaImpl_run,
      CryptoGames.CKA.corrImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
      StateT.run_get, pure_bind]
    rw [show (φ s).base.allowCorr tStar = s.base.allowCorr tStar from rfl,
      show (φ s).base.finished 1 tStar P = s.base.finished 1 tStar P from rfl]
    split_ifs <;> simp [φ]
  · simp [lazyCustomImpl, revealDhCustomImpl, revealDhOracleImpl, revealDhExposureImpl, φ]
  · simp only [lazyCustomImpl, revealDhCustomImpl, revealDhOracleImpl, revealDhProbeImpl,
      QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind, φ]
    cases hst : (s.base.st P).2 <;> simp
    split_ifs
    · cases hct : s.challCt <;> simp [hct]
      split_ifs <;> simp [hct, hybridCkaScheme, hst]
    · simp [hybridCkaScheme, hst]

omit [SampleableType Sc] in
private theorem revealDh_usedEpochGe_sendAdv {D : DHFun Sc Pt} {K : MlKem} {kdf : Pt → MlKemSS → CKey}
    {tStar bound : ℕ} {P : Party} {r : HybridCoins Sc} {s : RevealDhState Sc Pt} (hb : tStar - 1 ≤ bound)
    {z : Option (HybridMsg Pt × CKey) × RevealDhState Sc Pt}
    (hz : z ∈ support
      ((liftCkaImpl (CryptoGames.CKA.sendWithAdversaryCoinsImpl (hybridCkaScheme D K kdf) tStar) (P, r)).run s)) :
    usedEpochGe bound z.2 = usedEpochGe bound s := by
  simp only [liftCkaImpl_run, CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind,
    StateT.run_get, pure_bind] at hz
  by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true <;>
    simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set, StateT.run_pure,
      pure_bind, mem_support_pure_iff] at hz <;> rcases hz with rfl
  · rfl
  · have hle : s.base.epoch P + 1 + 2 ≤ tStar := by
      by_contra h
      simp [h] at h1
    exact usedEpochGe_upd_eq (by omega)

omit [SampleableType Sc] in
private theorem revealDh_usedEpochGe_receive {D : DHFun Sc Pt} {K : MlKem} {kdf : Pt → MlKemSS → CKey}
    {bound : ℕ} {P : Party} {s : RevealDhState Sc Pt} {z : Option Unit × RevealDhState Sc Pt}
    (hz : z ∈ support ((liftCkaImpl (CryptoGames.CKA.receiveImpl (hybridCkaScheme D K kdf)) P).run s)) :
    usedEpochGe bound z.2 = usedEpochGe bound s := by
  simp only [liftCkaImpl_run, CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases hcr : s.base.canReceive P; · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure,
    pure_bind, mem_support_pure_iff] at hz; rcases hz with rfl; rfl
  cases hm : s.base.lastMsg <;> simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;> rcases hz with rfl
  · rfl
  · have hcrEq : s.base.epoch P.other = s.base.epoch P + 1 := by simpa [GameState.canReceive] using hcr
    have hleOther := epoch_other_le_max (epoch := s.base.epoch) P
    exact usedEpochGe_upd_eq (by omega)

omit [Zero Pt] [SampleableType Sc] in
private theorem revealDh_support_state_eq_corr {tStar : ℕ} {P : Party} {s : RevealDhState Sc Pt}
    {z : Option (HybridState Sc Pt) × RevealDhState Sc Pt}
    (hz : z ∈ support
      ((liftCkaImpl
        (CryptoGames.CKA.corrImpl (State := HybridState Sc Pt) (Msg := HybridMsg Pt) 1 tStar) P).run s)) : z.2 = s := by
  simp only [liftCkaImpl_run, CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  split_ifs at hz <;> simp only [StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;> rcases hz with rfl <;> rfl

omit [SampleableType Sc] in
private theorem revealDh_support_state_eq_probe {D : DHFun Sc Pt} {K : MlKem} {kdf : Pt → MlKemSS → CKey}
    {tStar : ℕ} {P : Party} {T : HybridMsg Pt} {s : RevealDhState Sc Pt} {z : Option CKey × RevealDhState Sc Pt}
    (hz : z ∈ support ((revealDhProbeImpl D K kdf tStar (P, T)).run s)) : z.2 = s := by
  simp only [revealDhProbeImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases hst : (s.base.st P).2 <;> simp only [hst, StateT.run_pure, mem_support_pure_iff] at hz
  · rcases hz with rfl; rfl
  · split_ifs at hz
    · cases hct : s.challCt <;> simp only [hct, StateT.run_pure, mem_support_pure_iff] at hz
      · rcases hz with rfl; rfl
      · split_ifs at hz <;> simp only [StateT.run_pure, mem_support_pure_iff] at hz <;> rcases hz with rfl <;> rfl
    · simp only [StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; rfl

private theorem revealDh_usedEpochGe_send_std {D : DHFun Sc Pt} {K : MlKem} {kdf : Pt → MlKemSS → CKey}
    {tStar : ℕ} {P : Party} {s : RevealDhState Sc Pt} {z : Option (HybridMsg Pt × CKey) × RevealDhState Sc Pt}
    (hz : z ∈ support ((liftCkaImpl (CryptoGames.CKA.sendImpl (hybridCkaScheme D K kdf) tStar) P).run s)) :
    usedEpochGe tStar z.2 = usedEpochGe tStar s := by
  simp only [liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz; rcases hz with rfl; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
      StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
    have hne : s.base.epoch P + 1 ≠ tStar := by
      intro heq
      simp [heq] at h1
    have hm := epoch_eq_max_of_canSend hcs
    exact usedEpochGe_upd_eq (by omega)

private theorem revealDh_usedEpochGe_eagerSend {D : DHFun Sc Pt} {K : MlKem} {kdf : Pt → MlKemSS → CKey}
    {tStar : ℕ} {seedStar : MlKemSeed} {P : Party} {s : RevealDhState Sc Pt}
      {z : Option (HybridMsg Pt × CKey) × RevealDhState Sc Pt}
    (hz : z ∈ support ((eagerSendH D K kdf tStar seedStar P).run s)) :
    usedEpochGe tStar z.2 = usedEpochGe tStar s := by
  simp only [eagerSendH, StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; rfl
  · have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
    have hne : s.base.epoch P + 1 ≠ tStar := by
      intro heq
      simp [heq] at h1
    have hm := epoch_eq_max_of_canSend hcs
    by_cases h2 : (decide (2 ≤ tStar) && (s.base.epoch P + 1 == tStar - 1)) = true <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
        StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
        mem_support_pure_iff] at hz
    · rcases hz with ⟨_, _, _, _, rfl⟩; exact usedEpochGe_upd_eq (by omega)
    · rcases hz with ⟨_, _, rfl⟩; exact usedEpochGe_upd_eq (by omega)

omit [SampleableType Sc] in
private theorem eager_eq_lazy_revealDh_chall {R : Type} [SampleableType R]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (sendH lazyChall : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey)) (StateT (RevealDhState Sc Pt) ProbComp))
    (eagerChall : R → QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey)) (StateT (RevealDhState Sc Pt) ProbComp))
    (hsend : ∀ P s z, z ∈ support ((sendH P).run s) → usedEpochGe tStar z.2 = usedEpochGe tStar s)
    (hskip : ∀ r P s, (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true →
      (eagerChall r P).run s = pure (none, s) ∧ (lazyChall P).run s = pure (none, s))
    (huse : ∀ P s, (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = false →
      (do let r ← ($ᵗ R : ProbComp R); (eagerChall r P).run s) =ᵈ (lazyChall P).run s ∧
      ∀ r z, z ∈ support ((eagerChall r P).run s) → usedEpochGe tStar z.2 = true)
    (A : RevealDhAdversary Sc Pt CKey) (k : HybridKey Sc) :
    (do let r ← ($ᵗ R : ProbComp R)
        (simulateQ (revealDhCustomImpl D K kdf tStar sendH (eagerChall r)) A).run'
          { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }) =ᵈ
      (simulateQ (revealDhCustomImpl D K kdf tStar sendH lazyChall) A).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false } := by
  let hL := revealDhCustomImpl D K kdf tStar sendH lazyChall
  let hE (r : R) := revealDhCustomImpl D K kdf tStar sendH (eagerChall r)
  have hOther : ∀ (t : (unifSpec + RevealDhSpec Sc Pt CKey).Domain),
    (∀ P, t ≠ .inr (.inl (.inl (.inl (.inl (.inr P)))))) →
      ∀ r s, (hE r t).run s = (hL t).run s ∧ ∀ z ∈ support ((hL t).run s), usedEpochGe tStar z.2 =
        usedEpochGe tStar s := fun t hne r s => by
    rcases t with u | (((((P | ⟨P, r'⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · exact ⟨by simp only [hE, hL, revealDhCustomImpl, QueryImpl.add_apply_inl], fun z hz =>
                 by simp only [hL, revealDhCustomImpl,
                     QueryImpl.add_apply_inl] at hz; rw [mem_support_liftTarget_ofLift_run hz]⟩
    · exact ⟨by simp only [hE, hL, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl],
                 fun z hz => by simp only [hL, revealDhCustomImpl, QueryImpl.add_apply_inr,
                                 QueryImpl.add_apply_inl] at hz; exact hsend P s z hz⟩
    · exact ⟨by simp only [hE, hL, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl],
                 fun z hz => by simp only [hL, revealDhCustomImpl, QueryImpl.add_apply_inr,
                                 QueryImpl.add_apply_inl] at hz; exact revealDh_usedEpochGe_sendAdv (by omega) hz⟩
    · exact absurd rfl (hne P)
    · exact ⟨by simp only [hE, hL, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl],
                 fun z hz => by simp only [hL, revealDhCustomImpl, QueryImpl.add_apply_inr,
                                 QueryImpl.add_apply_inl] at hz; exact revealDh_usedEpochGe_receive hz⟩
    · exact ⟨by simp only [hE, hL, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl],
                 fun z hz => by simp only [hL, revealDhCustomImpl, QueryImpl.add_apply_inr,
                                 QueryImpl.add_apply_inl] at hz; rw [revealDh_support_state_eq_corr hz]⟩
    · exact ⟨by simp only [hE, hL, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl],
                 fun z hz => by simp only [hL, revealDhCustomImpl, QueryImpl.add_apply_inr,
                                 QueryImpl.add_apply_inl, revealDhExposureImpl, StateT.run_bind,
                                 StateT.run_get, StateT.run_pure, pure_bind,
                                   mem_support_pure_iff] at hz; rcases hz with rfl; rfl⟩
    · exact ⟨by simp only [hE, hL, revealDhCustomImpl, QueryImpl.add_apply_inr], fun z hz =>
                 by simp only [hL, revealDhCustomImpl,
                     QueryImpl.add_apply_inr] at hz; rw [revealDh_support_state_eq_probe hz]⟩
  refine eager_eq_lazy_single_use hL hE (usedEpochGe tStar) (fun r t s hu => ?_) (fun t s hu => ?_) A _
    (by simp [usedEpochGe, CryptoGames.CKA.initState]; omega)
  · by_cases hC : ∃ P, t = .inr (.inl (.inl (.inl (.inl (.inr P)))))
    · rcases hC with ⟨P, rfl⟩
      have hge : tStar ≤ max (s.base.epoch .A) (s.base.epoch .B) := by simpa [usedEpochGe] using hu
      have href : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true := by
        cases hcs : s.base.canSend P
        · simp
        have hm := epoch_eq_max_of_canSend hcs
        simp only [Bool.not_true, Bool.false_or, bne_iff_ne]
        omega
      obtain ⟨he, hl⟩ := hskip r P s href
      exact ⟨by simp only [hE, hL, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, he, hl],
                 fun z hz => by
        simp only [hL, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, hl,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact hu⟩
    · obtain ⟨heq, hpres⟩ := hOther t (fun P h => hC ⟨P, h⟩) r s; exact ⟨heq, fun z hz => (hpres z hz).trans hu⟩
  · by_cases hC : ∃ P, t = .inr (.inl (.inl (.inl (.inl (.inr P)))))
    · rcases hC with ⟨P, rfl⟩
      cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar)
      · exact Or.inr (huse P s h1)
      · exact Or.inl fun r => let ⟨he, hl⟩ := hskip r P s h1;
          ⟨by simp only [hE, hL, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, he, hl],
               fun z hz => by
            simp only [hL, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, hl,
              mem_support_pure_iff] at hz; rcases hz with rfl; exact hu⟩
    · exact Or.inl fun r =>
        let ⟨heq, hpres⟩ := hOther t (fun P h => hC ⟨P, h⟩) r s; ⟨heq, fun z hz => (hpres z hz).trans hu⟩

private theorem eagerM_eq_lazyCustom (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) (k : HybridKey Sc) :
    (do let mStar ← ($ᵗ MlKemRand : ProbComp MlKemRand)
        (simulateQ (eagerMImpl D K kdf tStar challKey mStar) A).run'
          { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }) =ᵈ
      (simulateQ (lazyCustomImpl D K kdf tStar challKey) A).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false } :=
  eager_eq_lazy_revealDh_chall D K kdf tStar ht _ _ _
    (fun _ _ _ hz => revealDh_usedEpochGe_send_std hz)
    (fun _ _ _ h1 => by simp only [eagerChallH, lazyChallH, StateT.run_bind, StateT.run_get, pure_bind,
                         h1, ↓reduceIte, StateT.run_pure]; exact ⟨trivial, trivial⟩)
    (fun P s h1 => by
      have hne : (s.base.epoch P + 1 != tStar) = false := by
        cases h : (s.base.epoch P + 1 != tStar) <;> simp only [h, Bool.or_true, Bool.true_eq_false] at h1 ⊢
      have heq : s.base.epoch P + 1 = tStar := by simpa [bne_iff_ne] using hne
      refine ⟨?_, fun mStar z hz => ?_⟩
      · simp only [eagerChallH, lazyChallH, StateT.run_bind, StateT.run_get, pure_bind, h1,
          Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc]
        refine EvalDistEq.trans ?_ ((evalDistEq_uniformSample_hybridCoins (Sc := Sc)).bind_left _).symm
        simp only [bind_assoc, pure_bind]
        exact (evalDistEq_bind_swap _ ($ᵗ Sc : ProbComp Sc) _).trans
          (EvalDistEq.bind_right _ fun _ => evalDistEq_bind_swap _ ($ᵗ MlKemSeed : ProbComp MlKemSeed) _)
      · simp only [eagerChallH, StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true,
          ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc,
          mem_support_bind_iff, mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, _, _, _, _, rfl⟩; unfold usedEpochGe GameState.afterSend
        have hge :=
          max_update_self_ge (epoch := s.base.epoch) (P := P)
            (n := s.base.epoch P + 1); simp only [decide_eq_true_eq]; omega) A k

private theorem eagerBoth_eq_eagerM (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht2 : 2 ≤ tStar) (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) (k : HybridKey Sc) (mStar : MlKemRand) :
    (do let seedStar ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
        (simulateQ (eagerBothImpl D K kdf tStar challKey seedStar mStar) A).run'
          { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }) =ᵈ
      (simulateQ (eagerMImpl D K kdf tStar challKey mStar) A).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false } := by
  let hL := eagerMImpl D K kdf tStar challKey mStar
  let hE (seedStar : MlKemSeed) := eagerBothImpl D K kdf tStar challKey seedStar mStar
  have hOther : ∀ (t : (unifSpec + RevealDhSpec Sc Pt CKey).Domain),
      (∀ P, t ≠ .inr (.inl (.inl (.inl (.inl (.inl (.inl P))))))) →
        (∀ P, t ≠ .inr (.inl (.inl (.inl (.inl (.inr P)))))) →
      ∀ seedStar s, (hE seedStar t).run s =
        (hL t).run s ∧ ∀ z ∈ support ((hL t).run s), usedEpochGe (tStar - 1) z.2 =
          usedEpochGe (tStar - 1) s := fun t hns hnc seedStar s => by
    rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · exact ⟨by simp only [hE, hL, eagerBothImpl, eagerMImpl, revealDhCustomImpl, QueryImpl.add_apply_inl],
                 fun z hz =>
                   by simp only [hL, eagerMImpl, revealDhCustomImpl,
                       QueryImpl.add_apply_inl] at hz; rw [mem_support_liftTarget_ofLift_run hz]⟩
    · exact absurd rfl (hns P)
    · exact ⟨by simp only [hE, hL, eagerBothImpl, eagerMImpl, revealDhCustomImpl, QueryImpl.add_apply_inr,
                 QueryImpl.add_apply_inl], fun z hz => by simp only [hL, eagerMImpl, revealDhCustomImpl,
                                                           QueryImpl.add_apply_inr,
                                                           QueryImpl.add_apply_inl] at hz; exact
                                                             revealDh_usedEpochGe_sendAdv le_rfl hz⟩
    · exact absurd rfl (hnc P)
    · exact ⟨by simp only [hE, hL, eagerBothImpl, eagerMImpl, revealDhCustomImpl, QueryImpl.add_apply_inr,
                 QueryImpl.add_apply_inl], fun z hz => by simp only [hL, eagerMImpl, revealDhCustomImpl,
                                                           QueryImpl.add_apply_inr,
                                                           QueryImpl.add_apply_inl] at hz; exact
                                                             revealDh_usedEpochGe_receive hz⟩
    · exact ⟨by simp only [hE, hL, eagerBothImpl, eagerMImpl, revealDhCustomImpl, QueryImpl.add_apply_inr,
                 QueryImpl.add_apply_inl], fun z hz => by simp only [hL, eagerMImpl, revealDhCustomImpl,
                                                           QueryImpl.add_apply_inr,
                                                           QueryImpl.add_apply_inl] at hz;
                                                             rw [revealDh_support_state_eq_corr hz]⟩
    · exact ⟨by simp only [hE, hL, eagerBothImpl, eagerMImpl, revealDhCustomImpl, QueryImpl.add_apply_inr,
                 QueryImpl.add_apply_inl], fun z hz => by simp only [hL, eagerMImpl, revealDhCustomImpl,
                                                           QueryImpl.add_apply_inr,
                                                           QueryImpl.add_apply_inl, revealDhExposureImpl,
                                                           StateT.run_bind, StateT.run_get,
                                                           StateT.run_pure, pure_bind,
                                                           mem_support_pure_iff] at hz; rcases hz with rfl; rfl⟩
    · exact ⟨by simp only [hE, hL, eagerBothImpl, eagerMImpl, revealDhCustomImpl, QueryImpl.add_apply_inr],
                 fun z hz =>
                   by simp only [hL, eagerMImpl, revealDhCustomImpl,
                       QueryImpl.add_apply_inr] at hz; rw [revealDh_support_state_eq_probe hz]⟩
  refine eager_eq_lazy_single_use hL hE (usedEpochGe (tStar - 1)) (fun seedStar t s hu => ?_) (fun t s hu => ?_) A _
    (by simp [usedEpochGe, CryptoGames.CKA.initState]; omega)
  · have hge : tStar - 1 ≤ max (s.base.epoch .A) (s.base.epoch .B) := by simpa [usedEpochGe] using hu
    by_cases hS : ∃ P, t = .inr (.inl (.inl (.inl (.inl (.inl (.inl P))))))
    · rcases hS with ⟨P, rfl⟩; refine ⟨?_, fun z hz => ?_⟩
      · simp only [hE, hL, eagerBothImpl, eagerMImpl, revealDhCustomImpl, eagerSendH,
          QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
          StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
        · simp [h1]
        have hcs : s.base.canSend P = true := by
          cases h : s.base.canSend P <;> simp only [h, Bool.not_false, Bool.true_or, not_true_eq_false] at h1 ⊢
        have hm := epoch_eq_max_of_canSend hcs
        have hne : (s.base.epoch P + 1 == tStar - 1) = false := by
          simp only [beq_eq_false_iff_ne]
          omega
        simp only [h1, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
      · simp only [hL, eagerMImpl, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hz; rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; simpa [usedEpochGe, GameState.afterSend] using max_update_ge_of_ge hge
                      (Nat.le_succ _)
    · by_cases hC : ∃ P, t = .inr (.inl (.inl (.inl (.inl (.inr P)))))
      · rcases hC with ⟨P, rfl⟩
        refine ⟨by simp only [hE, hL, eagerBothImpl, eagerMImpl, revealDhCustomImpl, QueryImpl.add_apply_inr,
                    QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [hL, eagerMImpl, revealDhCustomImpl, eagerChallH, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, _, _, _, _, rfl⟩; simpa [usedEpochGe,
                      GameState.afterSend] using max_update_ge_of_ge hge (Nat.le_succ _)
      · obtain ⟨heq, hpres⟩ :=
          hOther t (fun P h => hS ⟨P, h⟩) (fun P h => hC ⟨P, h⟩) seedStar s; exact
            ⟨heq, fun z hz => (hpres z hz).trans hu⟩
  · have hlt : max (s.base.epoch .A) (s.base.epoch .B) < tStar - 1 := by
      have : ¬(tStar - 1 ≤ max (s.base.epoch .A) (s.base.epoch .B)) := by simpa [usedEpochGe] using hu
      omega
    by_cases hS : ∃ P, t = .inr (.inl (.inl (.inl (.inl (.inl (.inl P))))))
    · rcases hS with ⟨P, rfl⟩
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
      · exact Or.inl fun _ =>
          ⟨by simp only [hE, hL, eagerBothImpl, eagerMImpl, revealDhCustomImpl, eagerSendH,
               QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
                 StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte, StateT.run_pure], fun z hz => by
          simp only [hL, eagerMImpl, revealDhCustomImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_bind,
            StateT.run_get, pure_bind, h1, ↓reduceIte, StateT.run_pure, pure_bind,
              mem_support_pure_iff] at hz; rcases hz with rfl; exact hu⟩
      · by_cases h2 : (s.base.epoch P + 1 == tStar - 1) = true
        · refine Or.inr ⟨?_, fun seedStar z hz => ?_⟩
          · simp only [hE, hL, eagerBothImpl, eagerMImpl, revealDhCustomImpl, eagerSendH,
              QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
              CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind, h1, h2, ht2,
              decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, bind_assoc]
            refine EvalDistEq.trans ?_ ((evalDistEq_uniformSample_hybridCoins (Sc := Sc)).bind_left _).symm
            simp only [bind_assoc, pure_bind]
            exact evalDistEq_bind_swap ($ᵗ MlKemSeed : ProbComp MlKemSeed) ($ᵗ Sc : ProbComp Sc) _
          · simp only [hE, eagerBothImpl, revealDhCustomImpl, eagerSendH, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, h1, h2, ht2,
              decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, _, _, rfl⟩; have heq : s.base.epoch P + 1 = tStar - 1 := by simpa using h2
            unfold usedEpochGe GameState.afterSend
            have hge :=
              max_update_self_ge (epoch := s.base.epoch) (P := P)
                (n := s.base.epoch P + 1); simp only [decide_eq_true_eq]; omega
        · refine Or.inl fun _ =>
            ⟨by simp only [hE, hL, eagerBothImpl, eagerMImpl, revealDhCustomImpl, eagerSendH,
                 QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
                   StateT.run_bind, StateT.run_get, pure_bind, h1, h2, Bool.and_false, Bool.false_eq_true,
                     ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc], fun z hz => ?_⟩
          simp only [hL, eagerMImpl, revealDhCustomImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_bind,
            StateT.run_get, pure_bind, h1, Bool.false_eq_true, ↓reduceIte, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          have hcs : s.base.canSend P = true := by
            cases h : s.base.canSend P <;> simp only [h, Bool.not_false, Bool.true_or, not_true_eq_false] at h1 ⊢
          have hm := epoch_eq_max_of_canSend hcs; have hne : s.base.epoch P + 1 ≠ tStar - 1 := by
            intro heq
            simp [heq] at h2
          exact (usedEpochGe_upd_eq (by omega)).trans hu
    · by_cases hC : ∃ P, t = .inr (.inl (.inl (.inl (.inl (.inr P)))))
      · rcases hC with ⟨P, rfl⟩
        exact Or.inl fun _ =>
          ⟨by simp only [hE, hL, eagerBothImpl, eagerMImpl, revealDhCustomImpl, QueryImpl.add_apply_inr,
               QueryImpl.add_apply_inl], fun z hz => by
          have hne : (s.base.epoch P + 1 != tStar) = true := by
            have : s.base.epoch P ≤ max (s.base.epoch .A) (s.base.epoch .B) := by cases P <;> simp
            simp only [bne_iff_ne]
            omega
          simp only [hL, eagerMImpl, revealDhCustomImpl, eagerChallH, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hne, Bool.or_true,
            ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact hu⟩
      · exact Or.inl fun seedStar =>
          let ⟨heq, hpres⟩ :=
            hOther t (fun P h => hS ⟨P, h⟩) (fun P h => hC ⟨P, h⟩) seedStar s; ⟨heq, fun z hz => (hpres z hz).trans hu⟩

private theorem eagerCustomBranch_eq_lazy (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey) (A : RevealDhAdversary Sc Pt CKey) :
    eagerCustomBranch D K kdf tStar challKey A =ᵈ lazyCustomBranch D K kdf tStar challKey A := by
  unfold eagerCustomBranch eagerInner lazyCustomBranch
  by_cases h1 : tStar = 1
  · subst h1
    have hEqImpl : ∀ sS mS, eagerBothImpl D K kdf 1 challKey sS mS = eagerMImpl D K kdf 1 challKey mS := fun sS mS => by
      apply QueryImpl.ext; intro t; rcases t with _ | (((((P | _) | _) | _) | _) | _) | _ <;> try rfl
      apply StateT.ext
      intro s
      simp only [eagerBothImpl, eagerMImpl, revealDhCustomImpl, eagerSendH, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      by_cases hc : (!(s.base.canSend P) || s.base.epoch P + 1 == 1) = true
      · simp only [hc, ↓reduceIte, StateT.run_pure, pure_bind]
      · simp only [hc, show decide (2 ≤ 1) = false from rfl, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind,
          bind_assoc]
    simp only [beq_self_eq_true, ↓reduceIte, pure_bind, hEqImpl]
    refine (EvalDistEq.bind_right _ fun _ => evalDistEq_bind_swap _ _ _).trans ((evalDistEq_bind_swap _ _ _).trans
      (EvalDistEq.trans ?_ ((evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed)).bind_left _).symm))
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.bind_right _ fun x₀ => EvalDistEq.bind_right _ fun sS =>
      eagerM_eq_lazyCustom D K kdf 1 le_rfl challKey A (x₀, sS)
  · have ht2 : 2 ≤ tStar := by omega
    simp only [show (tStar == 1) = false by simp [h1], Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine EvalDistEq.trans ?_ ((evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed)).bind_left _).symm
    simp only [bind_assoc, pure_bind]
    refine (EvalDistEq.bind_right _ fun _ => evalDistEq_bind_swap _ _ _).trans ((evalDistEq_bind_swap _ _ _).trans
      (EvalDistEq.bind_right _ fun x₀ => (EvalDistEq.bind_right _ fun _ => evalDistEq_bind_swap _ _ _).trans
        ((evalDistEq_bind_swap _ _ _).trans ((EvalDistEq.bind_right _ fun _ => evalDistEq_bind_swap _ _ _).trans
          ((EvalDistEq.bind_right _ fun s₀ => EvalDistEq.bind_right _ fun mS =>
            eagerBoth_eq_eagerM D K kdf tStar ht2 challKey A (x₀, s₀) mS).trans
            (EvalDistEq.bind_right _ fun s₀ => eagerM_eq_lazyCustom D K kdf tStar ht challKey A (x₀, s₀)))))))

/-! ## 4. Challenge-KEM Tracking Invariant and Hop 1 (ML-KEM-768 IND-CCA) -/

private structure KemTrackInv (tStar : ℕ) (pkStar : MlKemPk) (dkStar : MlKemDk)
    (ctOpt : Option MlKemCt) (s : RevealDhState Sc Pt) : Prop where
  pp : PingPongInv s.base.epoch
  role : RoleInv s.base.st s.base.epoch
  dkAtRecv : s.base.epoch (Party.senderOf tStar).other = tStar - 1 →
    (s.base.st (Party.senderOf tStar).other).2 = .dk dkStar
  pkInTransit : 2 ≤ tStar →
    s.base.epoch (Party.senderOf tStar).other = tStar - 1 →
    s.base.epoch (Party.senderOf tStar) = tStar - 2 →
    ∃ T, s.base.lastMsg = some T ∧ T.2.1 = pkStar
  pkAtSender : s.base.epoch (Party.senderOf tStar) = tStar - 1 →
    (s.base.st (Party.senderOf tStar)).2 = .ek pkStar
  ctMatch : ∀ ct, s.challCt = some ct → ct = ctOpt.getD defaultMlKemCt

private theorem not_isChallengeDkParty_of_canSend {State Msg : Type} {s : GameState State Msg}
    {tStar : ℕ} {P : Party} (hcs : s.canSend P = true) :
    isChallengeDkParty tStar s.epoch P = false := by
  unfold isChallengeDkParty
  by_cases h : 1 ≤ tStar ∧ P = (Party.senderOf tStar).other ∧ s.epoch P = tStar - 1
  · simp only [GameState.canSend, Bool.and_eq_true] at hcs
    have hS : (Party.senderOf tStar).sendsIn tStar = true := (party_sendsIn_iff_eq_senderOf _ _).mpr rfl
    have hR : (Party.senderOf tStar).other.sendsIn tStar = false := by
      rw [party_other_sendsIn, hS]
      rfl
    have h2 := hcs.2
    rw [show s.epoch P + 1 = tStar by omega, h.2.1] at h2
    exact absurd h2 (by rw [hR]; decide)
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    tauto

private theorem not_isChallengeDkParty_of_corr {State Msg : Type} {s : GameState State Msg}
    {tStar : ℕ} {P : Party} (hc : (s.allowCorr tStar || s.finished 1 tStar P) = true) :
    isChallengeDkParty tStar s.epoch P = false := by
  simp only [Bool.or_eq_true, GameState.allowCorr, GameState.finished, decide_eq_true_eq] at hc
  have : s.epoch P ≤ max (s.epoch .A) (s.epoch .B) := by cases P <;> simp
  unfold isChallengeDkParty
  by_cases ht : 1 ≤ tStar
  · have : s.epoch P ≠ tStar - 1 := by omega
    simp [ht, this]
  · simp [ht]

private theorem not_isChallengeDkParty_afterReceive {epoch : Party → ℕ}
    (hPP : PingPongInv epoch) {tStar : ℕ} {P : Party}
    (hcr : (epoch P.other == epoch P + 1) = true) :
    isChallengeDkParty tStar (Function.update epoch P (epoch P + 1)) P = false := by
  unfold isChallengeDkParty
  by_cases h : 1 ≤ tStar ∧ P = (Party.senderOf tStar).other ∧ epoch P + 1 = tStar - 1
  · have hR := senderOf_other_sendsIn_pred (show 2 ≤ tStar by omega)
    have hns := not_sendsIn_of_canReceive hPP hcr
    rw [h.2.2, h.2.1] at hns
    exact absurd hns (by rw [hR]; decide)
  · simp only [Function.update_self, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    tauto

omit [SampleableType Sc] in
private theorem kemTrackInv_init (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (seedStar : MlKemSeed) (ctOpt : Option MlKemCt)
    (x₀ : Sc) (s₀ : MlKemSeed) :
    let initK := if tStar = 1 then (x₀, seedStar) else (x₀, s₀)
    KemTrackInv tStar (mlkemKeyGen K seedStar).1 (mlkemKeyGen K seedStar).2 ctOpt
      { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false } := by
  refine ⟨pingPongInv_init, roleInv_init D K kdf _, ?_, ?_, ?_, fun _ h => by simp at h⟩
  · intro he; have h1 : tStar = 1 := by
      simp [CryptoGames.CKA.initState] at he
      omega
    subst h1
    simp [CryptoGames.CKA.initState, Party.senderOf, hybridCkaScheme]
  · intro _ he _
    simp [CryptoGames.CKA.initState] at he
    omega
  · intro he; have h1 : tStar = 1 := by
      simp [CryptoGames.CKA.initState] at he
      omega
    subst h1
    simp [CryptoGames.CKA.initState, Party.senderOf, hybridCkaScheme]

omit [SampleableType Sc] in
private theorem kemTrackInv_afterSend_nonPred (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    {tStar : ℕ} {pkStar : MlKemPk} {dkStar : MlKemDk} {ctOpt : Option MlKemCt}
    {s : RevealDhState Sc Pt} (hI : KemTrackInv tStar pkStar dkStar ctOpt s)
    {P : Party} (hcs : s.base.canSend P = true) (hne : s.base.epoch P + 1 ≠ tStar - 1) (r : HybridCoins Sc) :
    let out := (hybridCkaScheme D K kdf).send (s.base.st P) r
    KemTrackInv tStar pkStar dkStar ctOpt { s with base := s.base.afterSend P out.1 out.2.1 } := by
  have hS_ne_R : Party.senderOf tStar ≠ (Party.senderOf tStar).other := by cases Party.senderOf tStar <;> decide
  have hcsEq : s.base.epoch P = s.base.epoch P.other := ((by simpa [GameState.canSend] using hcs : _ ∧ _)).1
  refine ⟨pingPongInv_afterSend hI.pp hcs, roleInv_afterSend D K kdf hI.role hcs _, ?_, ?_, ?_, hI.ctMatch⟩
  · intro heR
    by_cases hPR : P = (Party.senderOf tStar).other
    · subst hPR
      simp [GameState.afterSend] at heR
      exact absurd heR hne
    · simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hPR)] at heR ⊢
      exact hI.dkAtRecv heR
  · intro ht2 heR heS
    by_cases hPR : P = (Party.senderOf tStar).other
    · subst hPR
      simp [GameState.afterSend] at heR
      exact absurd heR hne
    · have hPS : P = Party.senderOf tStar := by cases P <;> cases hS : Party.senderOf tStar <;> simp_all
      subst hPS
      simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hS_ne_R), Function.update_self] at heR heS
      omega
  · intro heS
    by_cases hPS : P = Party.senderOf tStar
    · subst hPS
      simp [GameState.afterSend] at heS
      exact absurd heS hne
    · simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hPS)] at heS ⊢
      exact hI.pkAtSender heS

private theorem kemTrackInv_preserved (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (seedStar : MlKemSeed) (mStar : MlKemRand) :
    let kp := mlkemKeyGen K seedStar
    let ctOpt := Prod.fst <$> mlkemEncaps K kp.1 mStar
    ∀ t s, KemTrackInv tStar kp.1 kp.2 ctOpt s →
      ∀ z ∈ support ((eagerBothImpl D K kdf tStar challKey seedStar mStar t).run s),
        KemTrackInv tStar kp.1 kp.2 ctOpt z.2 := by
  intro kp ctOpt t s hI z hz
  have hS_ne_R : Party.senderOf tStar ≠ (Party.senderOf tStar).other := by cases Party.senderOf tStar <;> decide
  rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
  · simp only [eagerBothImpl, revealDhCustomImpl, QueryImpl.add_apply_inl] at hz
    rw [mem_support_liftTarget_ofLift_run hz]
    exact hI
  · simp only [eagerBothImpl, revealDhCustomImpl, eagerSendH, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
    by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact hI
    · have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
      have hcsAnd : s.base.epoch P = s.base.epoch P.other ∧ P.sendsIn (s.base.epoch P + 1) = true := by
        simpa [GameState.canSend] using hcs
      by_cases h2 : (decide (2 ≤ tStar) && (s.base.epoch P + 1 == tStar - 1)) = true
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨x, _, m, _, rfl⟩
        have ht2 : 2 ≤ tStar := by
          simp at h2
          exact h2.1
        have heq : s.base.epoch P + 1 = tStar - 1 := by
          simp at h2
          exact h2.2
        have hPR : P = (Party.senderOf tStar).other := eq_senderOf_other_of_sendsIn_pred ht2 (heq ▸ hcsAnd.2)
        subst hPR
        refine ⟨pingPongInv_afterSend hI.pp hcs, roleInv_afterSend D K kdf hI.role hcs _,
          fun _ => by simp [GameState.afterSend, hybridCkaScheme, kp], fun _ _ _ =>
                       ⟨_, rfl, by simp [hybridCkaScheme, kp]⟩,
          fun heS => by
            simp only [GameState.afterSend, Function.update_of_ne hS_ne_R] at heS
            have : s.base.epoch (Party.senderOf tStar).other.other = s.base.epoch (Party.senderOf tStar) := by simp
            omega,
          hI.ctMatch⟩
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨r, _, rfl⟩; exact kemTrackInv_afterSend_nonPred D K kdf hI hcs
                    (by intro heq; simp [show 2 ≤ tStar by omega, heq] at h2) r
  · simp only [eagerBothImpl, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      liftCkaImpl_run, CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get,
      pure_bind] at hz
    by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true <;>
      simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set, StateT.run_pure,
        pure_bind, mem_support_pure_iff] at hz <;> rcases hz with rfl
    · exact hI
    · have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
      have hle : s.base.epoch P + 1 + 2 ≤ tStar := by
        by_contra h
        simp [h] at h1
      exact kemTrackInv_afterSend_nonPred D K kdf hI hcs (by omega) r
  · simp only [eagerBothImpl, revealDhCustomImpl, eagerChallH, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
    by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact hI
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
      rcases hz with ⟨x, _, seedNext, _, _, _, rfl⟩
      have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
      have hne : (s.base.epoch P + 1 != tStar) = false := by cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
      have heq : s.base.epoch P + 1 = tStar := by simpa [bne_iff_ne] using hne
      have hPS : P = Party.senderOf tStar :=
        (party_sendsIn_iff_eq_senderOf P tStar).mp (heq ▸ ((by simpa [GameState.canSend] using hcs : _ ∧ _)).2)
      subst hPS
      have hpk : (s.base.st (Party.senderOf tStar)).2 = .ek kp.1 := hI.pkAtSender (by omega)
      have hrole := by simpa [hybridCkaScheme] using roleInv_afterSend D K kdf hI.role hcs (x, (seedNext, mStar))
      refine ⟨pingPongInv_afterSend hI.pp hcs, hrole,
        fun heR =>
          by simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hS_ne_R)] at heR ⊢; exact hI.dkAtRecv heR,
        fun _ _ heS => by simp only [GameState.afterSend, Function.update_self] at heS; omega,
        fun heS => by simp only [GameState.afterSend, Function.update_self] at heS; omega,
        fun ct hct =>
          by simp only [Option.some.injEq] at hct; rw [← hct, hpk]; cases henc :
                                                                    mlkemEncaps K kp.1 mStar <;> simp [ctOpt, henc]⟩
  · simp only [eagerBothImpl, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      liftCkaImpl_run, CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
    cases hcr : s.base.canReceive P; · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure,
      pure_bind, mem_support_pure_iff] at hz; rcases hz with rfl; exact hI
    cases hm : s.base.lastMsg <;> simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;> rcases hz with rfl
    · exact hI
    · rename_i T; have hcrEq : s.base.epoch P.other = s.base.epoch P + 1 := by simpa [GameState.canReceive] using hcr
      refine ⟨pingPongInv_afterReceive hI.pp hcr, roleInv_afterReceive D K kdf hI.pp hI.role hcr T, ?_, ?_,
        ?_, hI.ctMatch⟩
      · intro heR
        by_cases hPR : P = (Party.senderOf tStar).other
        · subst hPR
          simp only [GameState.afterReceive, Function.update_self] at heR
          have hnot :=
            not_isChallengeDkParty_afterReceive hI.pp (tStar := tStar) hcr; simp [isChallengeDkParty, ht, heR] at hnot
        · simp only [GameState.afterReceive, Function.update_of_ne (Ne.symm hPR)] at heR ⊢
          exact hI.dkAtRecv heR
      · intro ht2 heR heS
        by_cases hPR : P = (Party.senderOf tStar).other
        · subst hPR
          simp only [GameState.afterReceive, Function.update_self] at heR
          have hnot :=
            not_isChallengeDkParty_afterReceive hI.pp (tStar := tStar) hcr; simp [isChallengeDkParty, ht, heR] at hnot
        · have hPS : P = Party.senderOf tStar := by cases P <;> cases hS : Party.senderOf tStar <;> simp_all
          subst hPS
          simp only [GameState.afterReceive, Function.update_self, Function.update_of_ne (Ne.symm hS_ne_R)] at heR heS
          omega
      · intro heS
        by_cases hPS : P = Party.senderOf tStar
        · subst hPS
          simp only [GameState.afterReceive, Function.update_self] at heS ⊢
          obtain ⟨T', hT', hpk'⟩ :=
            hI.pkInTransit
              (by omega) (by omega) (by omega); rw [hm] at hT'; cases Option.some.inj hT'; simp [hybridCkaScheme, hpk']
        · simp only [GameState.afterReceive, Function.update_of_ne (Ne.symm hPS)] at heS ⊢
          exact hI.pkAtSender heS
  · simp only [eagerBothImpl, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
    rw [revealDh_support_state_eq_corr hz]
    exact hI
  · simp only [eagerBothImpl, revealDhCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
      mem_support_pure_iff] at hz; rcases hz with rfl; exact hI
  · simp only [eagerBothImpl, revealDhCustomImpl, QueryImpl.add_apply_inr] at hz
    rw [revealDh_support_state_eq_probe hz]
    exact hI

private structure RedRel (tStar : ℕ) (pkStar : MlKemPk) (dkStar : MlKemDk) (ctStar : MlKemCt)
    (s_red s_real : RevealDhState Sc Pt) : Prop where
  inv : KemTrackInv tStar pkStar dkStar (some ctStar) s_real
  epochEq : s_red.base.epoch = s_real.base.epoch
  lastMsgEq : s_red.base.lastMsg = s_real.base.lastMsg
  challCtEq : s_red.challCt = s_real.challCt
  bRed : s_red.base.b = false
  bReal : s_real.base.b = false
  dhEq : ∀ P, (s_red.base.st P).1 = (s_real.base.st P).1
  kemEqOfNotCh : ∀ P, isChallengeDkParty tStar s_real.base.epoch P = false →
    (s_red.base.st P).2 = (s_real.base.st P).2
  kemDummyOfCh : ∀ P, isChallengeDkParty tStar s_real.base.epoch P = true →
    (s_red.base.st P).2 = .dk defaultMlKemDk

omit [Zero Pt] [SampleableType Sc] in
private theorem redRel_st_eq_of_not_ch {tStar : ℕ} {pkStar : MlKemPk} {dkStar : MlKemDk}
    {ctStar : MlKemCt} {s₁ s₂ : RevealDhState Sc Pt}
    (hR : RedRel tStar pkStar dkStar ctStar s₁ s₂) {P : Party}
    (hnot : isChallengeDkParty tStar s₂.base.epoch P = false) :
    s₁.base.st P = s₂.base.st P :=
  Prod.ext (hR.dhEq P) (hR.kemEqOfNotCh P hnot)

omit [Zero Pt] [SampleableType Sc] in
/-- Generic `RedRel` step for any single-party state+epoch update `(P, st₁, st₂, m₁, m₂, ct₁, ct₂)`. -/
private theorem redRel_update {tStar : ℕ} {pkStar : MlKemPk} {dkStar : MlKemDk} {ctStar : MlKemCt}
    {s₁ s₂ : RevealDhState Sc Pt} (hR : RedRel tStar pkStar dkStar ctStar s₁ s₂)
    {P : Party} {st₁ st₂ : HybridState Sc Pt} {lm₁ lm₂ : Option (HybridMsg Pt)}
    {ct₁ ct₂ : Option MlKemCt}
    (hinv' : KemTrackInv tStar pkStar dkStar (some ctStar)
      { base := { st := Function.update s₂.base.st P st₂,
                  epoch := Function.update s₂.base.epoch P (s₂.base.epoch P + 1),
                  b := s₂.base.b, lastMsg := lm₂ },
        challCt := ct₂ })
    (hlm : lm₁ = lm₂) (hct : ct₁ = ct₂) (hdh : st₁.1 = st₂.1)
    (hkemNot : isChallengeDkParty tStar (Function.update s₂.base.epoch P (s₂.base.epoch P + 1)) P = false →
      st₁.2 = st₂.2)
    (hkemCh : isChallengeDkParty tStar (Function.update s₂.base.epoch P (s₂.base.epoch P + 1)) P = true →
      st₁.2 = .dk defaultMlKemDk) :
    RedRel tStar pkStar dkStar ctStar
      { base := { st := Function.update s₁.base.st P st₁,
                  epoch := Function.update s₁.base.epoch P (s₁.base.epoch P + 1),
                  b := s₁.base.b, lastMsg := lm₁ },
        challCt := ct₁ }
      { base := { st := Function.update s₂.base.st P st₂,
                  epoch := Function.update s₂.base.epoch P (s₂.base.epoch P + 1),
                  b := s₂.base.b, lastMsg := lm₂ },
        challCt := ct₂ } := by
  refine ⟨hinv', by simp [hR.epochEq], hlm, hct, hR.bRed, hR.bReal, ?_, ?_, ?_⟩
  · intro Q
    by_cases h : Q = P
    · subst h
      simp [hdh]
    · simp [Function.update_of_ne h, hR.dhEq Q]
  · intro Q hnotQ
    by_cases h : Q = P
    · subst h
      simpa using hkemNot hnotQ
    · simp only [Function.update_of_ne h] at hnotQ ⊢
      exact hR.kemEqOfNotCh Q (by simpa [isChallengeDkParty, Function.update_of_ne h] using hnotQ)
  · intro Q hchQ
    by_cases h : Q = P
    · subst h
      simpa using hkemCh hchQ
    · simp only [Function.update_of_ne h] at hchQ ⊢
      exact hR.kemDummyOfCh Q (by simpa [isChallengeDkParty, Function.update_of_ne h] using hchQ)

private theorem sim_redMlKemCca_eq_eagerInner (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar) (A : RevealDhAdversary Sc Pt CKey)
    (seedStar : MlKemSeed) (mStar : MlKemRand) (ctStar : MlKemCt) (ssReal ssStar : MlKemSS)
    (henc : mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar = some (ctStar, ssReal)) :
    let kp := mlkemKeyGen K seedStar
    let decImpl : QueryImpl mlkemDecapsSpec ProbComp :=
      QueryImpl.mk fun ct => if ct == ctStar then pure none else pure (some (mlkemDecaps K kp.2 ct))
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + decImpl) (redMlKemCca D K kdf tStar A kp.1 ctStar ssStar) =ᵈ
      eagerInner D K kdf tStar (fun dh _ => pure (kdf dh ssStar)) A seedStar mStar := by
  intro kp decImpl
  let outer : QueryImpl (unifSpec + mlkemDecapsSpec) ProbComp := QueryImpl.ofLift unifSpec ProbComp + decImpl
  have hne0 : (tStar == 0) = false := by
    simp
    omega
  unfold redMlKemCca eagerInner
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_liftProbTo]
  refine EvalDistEq.bind_right _ fun x₀ => ?_
  have hcouple : ∀ (s₀ : MlKemSeed),
      let initRed : RevealDhState Sc Pt :=
        if tStar == 1 then
          { base :=
            { b := false, st :=
              fun P => match P with | .A => ((dhScheme D).initA x₀, .ek kp.1)
                                    | .B => ((dhScheme D).initB x₀, .dk defaultMlKemDk) } }
        else { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) (x₀, s₀) false }
      let initK := if tStar == 1 then (x₀, seedStar) else (x₀, s₀)
      simulateQ outer ((simulateQ (redMlKemCcaImpl D K kdf tStar kp.1 ctStar ssStar) A).run' initRed) =ᵈ
        (simulateQ (eagerBothImpl D K kdf tStar (fun dh _ => pure (kdf dh ssStar)) seedStar mStar) A).run'
          { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false } := fun s₀ => by
    intro initRed initK
    rw [QueryImpl.simulateQ_mapStateTBase_run']
    let initReal : RevealDhState Sc Pt := { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false }
    have hctOpt : Prod.fst <$> mlkemEncaps K kp.1 mStar = some ctStar := by simp [kp, henc]
    have hinitInv : KemTrackInv tStar kp.1 kp.2 (some ctStar) initReal := by
      have h := kemTrackInv_init D K kdf tStar ht seedStar (some ctStar) x₀ s₀
      by_cases h1 : tStar = 1 <;> simpa [initReal, initK, kp, h1] using h
    have hinitRel : RedRel tStar kp.1 kp.2 ctStar initRed initReal :=
      ⟨hinitInv, by by_cases h1 : tStar == 1 <;> simp [initRed, initReal, h1, CryptoGames.CKA.initState],
        by by_cases h1 : tStar == 1 <;> simp [initRed, initReal, h1, CryptoGames.CKA.initState],
        by by_cases h1 : tStar == 1 <;> simp [initRed, initReal, h1],
        by by_cases h1 : tStar == 1 <;> simp [initRed, h1, CryptoGames.CKA.initState],
        by simp [initReal, CryptoGames.CKA.initState],
        fun P => by by_cases h1 :
                     tStar == 1 <;> [cases P <;> simp [initRed, initReal, initK, h1,
                       CryptoGames.CKA.initState, hybridCkaScheme]; simp [initRed, initReal, initK, h1]],
        fun P hnot => by
          by_cases h1 : tStar == 1
          · have ht1 : tStar = 1 := by simpa using h1
            subst ht1
            cases P <;> simp [initRed, initReal, initK, CryptoGames.CKA.initState, hybridCkaScheme, kp,
              isChallengeDkParty, Party.senderOf] at hnot ⊢
          · simp [initRed, initReal, initK, h1],
        fun P hch => by
          by_cases h1 : tStar == 1
          · have ht1 : tStar = 1 := by simpa using h1
            subst ht1
            cases P <;> simp [initRed, initReal, CryptoGames.CKA.initState, isChallengeDkParty, Party.senderOf] at hch ⊢
          · have : tStar ≠ 1 := by simpa using h1
            simp [isChallengeDkParty, initReal, CryptoGames.CKA.initState] at hch; omega⟩
    refine evalDistEq_simulateQ_run'_of_rel _ _ (RedRel tStar kp.1 kp.2 ctStar)
      (fun t s₁ s₂ hR k₁ k₂ hk => ?_) A hinitRel
    have hcanSendEq : ∀ P, s₁.base.canSend P = s₂.base.canSend P := fun P => by simp [GameState.canSend, hR.epochEq]
    have hcanRecvEq : ∀ P, s₁.base.canReceive P = s₂.base.canReceive P :=
      fun P => by simp [GameState.canReceive, hR.epochEq]
    have hallowEq : s₁.base.allowCorr tStar = s₂.base.allowCorr tStar := by simp [GameState.allowCorr, hR.epochEq]
    have hfinEq : ∀ P, s₁.base.finished 1 tStar P = s₂.base.finished 1 tStar P :=
      fun P => by simp [GameState.finished, hR.epochEq]
    have hpres : ∀ t z,
      z ∈ support ((eagerBothImpl D K kdf tStar (fun dh _ => pure (kdf dh ssStar)) seedStar mStar t).run s₂) →
        KemTrackInv tStar kp.1 kp.2 (some ctStar) z.2 :=
      fun t z hz =>
        hctOpt ▸ kemTrackInv_preserved D K kdf tStar ht (fun dh _ => pure (kdf dh ssStar)) seedStar mStar t s₂
          (hctOpt ▸ hR.inv) z hz
    have hS_ne_R : Party.senderOf tStar ≠ (Party.senderOf tStar).other := by cases Party.senderOf tStar <;> decide
    rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        revealDhCustomImpl, QueryImpl.add_apply_inl, liftM_stateT_run, simulateQ_bind, simulateQ_pure,
        simulateQ_query_apply, outer, bind_assoc, pure_bind]
      exact EvalDistEq.bind_right _ fun a => hk a s₁ s₂ hR
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        revealDhCustomImpl, eagerSendH, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind, hcanSendEq, hR.epochEq]
      by_cases h1 : (!(s₂.base.canSend P) || s₂.base.epoch P + 1 == tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
        exact hk none s₁ s₂ hR
      · have hcs : s₂.base.canSend P = true := by cases h : s₂.base.canSend P <;> simp only [h,
                                                   Bool.not_false, Bool.true_or, not_true_eq_false] at h1 ⊢
        have hstEq : s₁.base.st P = s₂.base.st P := redRel_st_eq_of_not_ch hR (not_isChallengeDkParty_of_canSend hcs)
        by_cases h2 : (decide (2 ≤ tStar) && (s₂.base.epoch P + 1 == tStar - 1)) = true
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            outer, simulateQ_liftProbTo]
          refine EvalDistEq.bind_right _ fun x => EvalDistEq.bind_right _ fun m => ?_
          have ht2 : 2 ≤ tStar := by
            simp at h2
            exact h2.1
          have heq : s₂.base.epoch P + 1 = tStar - 1 := by
            simp at h2
            exact h2.2
          have hPR : P = (Party.senderOf tStar).other :=
            eq_senderOf_other_of_sendsIn_pred ht2 (heq ▸ ((by simpa [GameState.canSend] using hcs : _ ∧ _)).2)
          have hinv' :=
            hpres (.inr (.inl (.inl (.inl (.inl (.inl (.inl P))))))) _
              (by simp only [eagerBothImpl, revealDhCustomImpl, eagerSendH, QueryImpl.add_apply_inr,
                   QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, h1, h2,
                   Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
                   bind_assoc, mem_support_bind_iff, mem_support_pure_iff]; exact ⟨x, by simp, m, by simp, rfl⟩)
          simp only [hstEq, hybridCkaScheme, kp]
          cases hst : (s₂.base.st P).2 <;>
            exact hk _ _ _
              (redRel_update hR
                (by simpa [GameState.afterSend, hybridCkaScheme, hst, kp] using hinv') rfl hR.challCtEq rfl
                     (fun hnot => absurd hnot (by simp [isChallengeDkParty, ht, ← hPR, heq])) (fun _ => rfl))
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            outer, simulateQ_liftProbTo, hstEq]
          refine EvalDistEq.bind_right _ fun r => hk _ _ _ ?_
          have hnePred : s₂.base.epoch P + 1 ≠ tStar - 1 := by
            intro heq
            simp [show 2 ≤ tStar by omega, heq] at h2
          have hinv' :=
            hpres (.inr (.inl (.inl (.inl (.inl (.inl (.inl P))))))) _
              (by simp only [eagerBothImpl, revealDhCustomImpl, eagerSendH, QueryImpl.add_apply_inr,
                   QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, h1, h2,
                   Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
                   bind_assoc, mem_support_bind_iff, mem_support_pure_iff]; exact ⟨r, by simp, rfl⟩)
          exact redRel_update hR
            (by simpa [GameState.afterSend] using hinv') rfl hR.challCtEq rfl (fun _ => rfl)
                 (fun hch => by simp [isChallengeDkParty, hnePred] at hch)
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        revealDhCustomImpl, liftCkaImpl_run, CryptoGames.CKA.sendWithAdversaryCoinsImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind,
        hcanSendEq, hR.epochEq]
      by_cases h1 : (!(s₂.base.canSend P) || !decide (s₂.base.epoch P + 1 + 2 ≤ tStar)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure]
        exact hk none s₁ s₂ hR
      · have hcs : s₂.base.canSend P = true := by cases h : s₂.base.canSend P <;> simp only [h,
                                                   Bool.not_false, Bool.true_or, not_true_eq_false] at h1 ⊢
        have hle : s₂.base.epoch P + 1 + 2 ≤ tStar := by
          by_contra h
          simp [h] at h1
        have hstEq : s₁.base.st P = s₂.base.st P := redRel_st_eq_of_not_ch hR (not_isChallengeDkParty_of_canSend hcs)
        simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
          pure_bind, simulateQ_pure, hstEq]
        have hinv' :=
          hpres (.inr (.inl (.inl (.inl (.inl (.inl (.inr (P, r)))))))) _
            (by simp only [eagerBothImpl, revealDhCustomImpl, QueryImpl.add_apply_inr,
                 QueryImpl.add_apply_inl, liftCkaImpl_run, CryptoGames.CKA.sendWithAdversaryCoinsImpl,
                 StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true, ↓reduceIte,
                 StateT.run_set, StateT.run_pure, mem_support_pure_iff]; rfl)
        exact hk _ _ _
          (redRel_update hR
            (by simpa [GameState.afterSend] using hinv') rfl hR.challCtEq rfl (fun _ => rfl)
                 (fun hch => by simp only [isChallengeDkParty, Function.update_self, Bool.and_eq_true,
                                 beq_iff_eq] at hch; omega))
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        revealDhCustomImpl, eagerChallH, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind, hcanSendEq, hR.epochEq]
      by_cases h1 : (!(s₂.base.canSend P) || s₂.base.epoch P + 1 != tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
        exact hk none s₁ s₂ hR
      · have hcs : s₂.base.canSend P = true := by cases h : s₂.base.canSend P <;> simp only [h,
                                                   Bool.not_false, Bool.true_or, not_true_eq_false] at h1 ⊢
        have hne : (s₂.base.epoch P + 1 != tStar) = false := by
          cases h : (s₂.base.epoch P + 1 != tStar) <;> simp only [h, Bool.or_true, not_true_eq_false] at h1 ⊢
        have heq : s₂.base.epoch P + 1 = tStar := by simpa [bne_iff_ne] using hne
        have hPS : P = Party.senderOf tStar :=
          (party_sendsIn_iff_eq_senderOf P tStar).mp (heq ▸ ((by simpa [GameState.canSend] using hcs : _ ∧ _)).2)
        have hpk : (s₂.base.st P).2 = .ek kp.1 := hPS ▸ hR.inv.pkAtSender (by rw [← hPS]; omega)
        simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, outer,
          simulateQ_liftProbTo, hpk, kp, henc, Option.getD_some, hR.dhEq P]
        refine EvalDistEq.bind_right _ fun x => EvalDistEq.bind_right _ fun seedNext => hk _ _ _ ?_
        have hinv' :=
          hpres (.inr (.inl (.inl (.inl (.inl (.inr P)))))) _
            (by simp only [eagerBothImpl, revealDhCustomImpl, eagerChallH, QueryImpl.add_apply_inr,
                 QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, h1,
                 Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
                 bind_assoc, hpk, kp, henc, Option.getD_some, mem_support_bind_iff,
                   mem_support_pure_iff]; exact ⟨x, by simp, seedNext, by simp, rfl⟩)
        exact redRel_update hR
          (by simpa [GameState.afterSend] using hinv') rfl rfl rfl (fun _ => rfl)
               (fun hch => by simp only [isChallengeDkParty, Function.update_self, Bool.and_eq_true,
                               beq_iff_eq] at hch; exact absurd hch.1.2 (hPS ▸ hS_ne_R))
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        revealDhCustomImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hcanRecvEq, hR.lastMsgEq]
      cases hcr : s₂.base.canReceive P
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure]
        exact hk none s₁ s₂ hR
      cases hm : s₂.base.lastMsg
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure]
        exact hk none s₁ s₂ hR
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, simulateQ_pure]
        have hinv' :=
          hpres (.inr (.inl (.inl (.inl (.inr P))))) _ (by simp only [eagerBothImpl, revealDhCustomImpl,
                                                            QueryImpl.add_apply_inr,
                                                            QueryImpl.add_apply_inl, liftCkaImpl_run,
                                                            CryptoGames.CKA.receiveImpl, StateT.run_bind,
                                                            StateT.run_get, pure_bind, hcr, hm,
                                                            Bool.not_true, Bool.false_eq_true,
                                                            ↓reduceIte, StateT.run_set, StateT.run_pure,
                                                            mem_support_pure_iff]; rfl)
        exact hk (some ()) _ _
          (redRel_update hR
            (by simpa [GameState.afterReceive] using hinv') hR.lastMsgEq hR.challCtEq
                 (by simp [hybridCkaScheme, hR.dhEq P]) (fun _ => by simp [hybridCkaScheme])
                                                                      (fun hch =>
                                                                        absurd hch
                                                                          (by rw [not_isChallengeDkParty_afterReceive hR.inv.pp (tStar := tStar) hcr]; decide)))
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        revealDhCustomImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hallowEq, hfinEq]
      by_cases h1 : (s₂.base.allowCorr tStar || s₂.base.finished 1 tStar P) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
          redRel_st_eq_of_not_ch hR (not_isChallengeDkParty_of_corr h1)]
        exact hk _ s₁ s₂ hR
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure]
        exact hk none s₁ s₂ hR
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        revealDhCustomImpl, revealDhExposureImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, simulateQ_pure, hR.dhEq P]
      exact hk _ s₁ s₂ hR
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        revealDhCustomImpl, revealDhProbeImpl, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get,
        pure_bind, hR.epochEq, hR.challCtEq]
      by_cases hch : isChallengeDkParty tStar s₂.base.epoch P = true
      · have hP_eq : P = (Party.senderOf tStar).other := by
          simp [isChallengeDkParty] at hch
          exact hch.1.2
        have hep_eq : s₂.base.epoch P = tStar - 1 := by
          simp [isChallengeDkParty] at hch
          exact hch.2
        have hdk2 : (s₂.base.st P).2 = .dk kp.2 := by
          rw [hP_eq] at hep_eq ⊢
          exact hR.inv.dkAtRecv hep_eq
        simp only [hR.kemDummyOfCh P hch, hdk2, hch, ↓reduceIte]
        cases hct : s₂.challCt with
        | none =>
          simp only [StateT.run_pure, simulateQ_pure, pure_bind]
          exact hk none s₁ s₂ hR
        | some ct =>
          rw [show ct = ctStar by simpa using hR.inv.ctMatch ct hct]
          by_cases heq : (T.2.2 == ctStar) = true
          · simp only [heq, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
            exact hk none s₁ s₂ hR
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_pure, pure_bind, bind_assoc, mlkemDecapsQuery, simulateQ_bind, simulateQ_pure,
              simulateQ_query_apply, outer, QueryImpl.add_apply_inr, decImpl, hybridCkaScheme, hR.dhEq P,
              hdk2]
            exact hk _ s₁ s₂ hR
      · have hnot : isChallengeDkParty tStar s₂.base.epoch P = false := Bool.eq_false_iff.mpr hch
        simp only [redRel_st_eq_of_not_ch hR hnot, hnot, Bool.false_eq_true, ↓reduceIte]
        cases (s₂.base.st P).2 <;> simp only [StateT.run_pure, simulateQ_pure, pure_bind] <;> exact hk _ s₁ s₂ hR
  by_cases h1 : tStar == 1
  · simp only [h1, ↓reduceIte, pure_bind]
    simpa only [h1, ↓reduceIte] using hcouple defaultMlKemSeed
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_liftProbTo, pure_bind]
    exact EvalDistEq.bind_right _ fun s₀ => by simpa only [h1, Bool.false_eq_true, ↓reduceIte] using hcouple s₀

private theorem eagerSs_eq_eagerRandAlways (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar) (A : RevealDhAdversary Sc Pt CKey)
    (seedStar : MlKemSeed) (mStar : MlKemRand) :
    (do let ssStar ← ($ᵗ MlKemSS : ProbComp MlKemSS)
        eagerInner D K kdf tStar (fun dh _ => pure (kdf dh ssStar)) A seedStar mStar) =ᵈ
      eagerInner D K kdf tStar (challKeyRandAlways kdf) A seedStar mStar := by
  unfold eagerInner
  have hswap : ∀ k : HybridKey Sc,
      (do let ssStar ← ($ᵗ MlKemSS : ProbComp MlKemSS)
          (simulateQ (eagerBothImpl D K kdf tStar (fun dh _ => pure (kdf dh ssStar)) seedStar mStar) A).run'
            { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }) =ᵈ
        (simulateQ (eagerBothImpl D K kdf tStar (challKeyRandAlways kdf) seedStar mStar) A).run'
          { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false } := fun k =>
    eager_eq_lazy_revealDh_chall D K kdf tStar ht _ _ _ (fun _ _ _ hz => revealDh_usedEpochGe_eagerSend hz)
      (fun _ _ _ h1 => by simp only [eagerChallH, StateT.run_bind, StateT.run_get, pure_bind, h1,
                           ↓reduceIte, StateT.run_pure]; exact ⟨trivial, trivial⟩)
      (fun P s h1 => by
        have hne : (s.base.epoch P + 1 != tStar) = false := by
          cases h : (s.base.epoch P + 1 != tStar) <;> simp only [h, Bool.or_true, Bool.true_eq_false] at h1 ⊢
        have heq : s.base.epoch P + 1 = tStar := by simpa [bne_iff_ne] using hne
        refine ⟨?_, fun ssStar z hz => ?_⟩
        · simp only [eagerChallH, challKeyRandAlways, StateT.run_bind, StateT.run_get, pure_bind, h1,
            Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
            bind_assoc]
          exact (evalDistEq_bind_swap _ ($ᵗ Sc : ProbComp Sc) _).trans
            (EvalDistEq.bind_right _ fun _ => evalDistEq_bind_swap _ ($ᵗ MlKemSeed : ProbComp MlKemSeed) _)
        · simp only [eagerChallH, StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true,
            ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc,
            mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, _, _, rfl⟩; unfold usedEpochGe GameState.afterSend
          have hge :=
            max_update_self_ge (epoch := s.base.epoch) (P := P)
              (n := s.base.epoch P + 1); simp only [decide_eq_true_eq]; omega) A k
  refine (evalDistEq_bind_swap _ ($ᵗ Sc : ProbComp Sc) _).trans (EvalDistEq.bind_right _ fun x₀ => ?_)
  by_cases h1 : tStar == 1
  · simp only [h1, ↓reduceIte, pure_bind]
    exact hswap (x₀, seedStar)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact (evalDistEq_bind_swap _ ($ᵗ MlKemSeed : ProbComp MlKemSeed) _).trans
      (EvalDistEq.bind_right _ fun s₀ => hswap (x₀, s₀))

private theorem eagerInner_congr_challKey (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (ck₁ ck₂ : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) (seedStar : MlKemSeed) (mStar : MlKemRand)
    (hck : ∀ dh, ck₁ dh (mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar) =ᵈ
      ck₂ dh (mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar)) :
    eagerInner D K kdf tStar ck₁ A seedStar mStar =ᵈ eagerInner D K kdf tStar ck₂ A seedStar mStar := by
  let kp := mlkemKeyGen K seedStar
  let ctOpt := Prod.fst <$> mlkemEncaps K kp.1 mStar
  unfold eagerInner
  refine EvalDistEq.bind_right _ fun x₀ => ?_
  have hrun : ∀ s₀ : MlKemSeed,
      let initK := if tStar == 1 then (x₀, seedStar) else (x₀, s₀)
      (simulateQ (eagerBothImpl D K kdf tStar ck₁ seedStar mStar) A).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false } =ᵈ
      (simulateQ (eagerBothImpl D K kdf tStar ck₂ seedStar mStar) A).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false } := fun s₀ => by
    dsimp only
    have hinit : KemTrackInv tStar kp.1 kp.2 ctOpt
      { base :=
        CryptoGames.CKA.initState (hybridCkaScheme D K kdf)
          (if tStar == 1 then (x₀, seedStar) else (x₀, s₀)) false } := by
      have h := kemTrackInv_init D K kdf tStar ht seedStar ctOpt x₀ s₀
      by_cases h1 : tStar = 1 <;> simpa [kp, h1] using h
    refine evalDistEq_simulateQ_run'_of_map _ _ (KemTrackInv tStar kp.1 kp.2 ctOpt) id
      (kemTrackInv_preserved D K kdf tStar ht ck₁ seedStar mStar) (fun t s hI => ?_) A hinit
    rw [SingleUseBase.map_snd_id]
    rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩ <;>
      try (simp only [id_eq, eagerBothImpl, revealDhCustomImpl, QueryImpl.add_apply_inl,
            QueryImpl.add_apply_inr]; exact EvalDistEq.rfl)
    simp only [id_eq, eagerBothImpl, revealDhCustomImpl, eagerChallH, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
    · simp only [h1, ↓reduceIte]
      exact EvalDistEq.rfl
    have hcs : s.base.canSend P = true := by
      cases h : s.base.canSend P <;> simp only [h, Bool.not_false, Bool.true_or, not_true_eq_false] at h1 ⊢
    have hne : (s.base.epoch P + 1 != tStar) = false := by
      cases h : (s.base.epoch P + 1 != tStar) <;> simp only [h, Bool.or_true, not_true_eq_false] at h1 ⊢
    have heq : s.base.epoch P + 1 = tStar := by simpa [bne_iff_ne] using hne
    have hPS : P = Party.senderOf tStar :=
      (party_sendsIn_iff_eq_senderOf P tStar).mp (heq ▸ ((by simpa [GameState.canSend] using hcs : _ ∧ _)).2)
    have hpk : (s.base.st P).2 = .ek kp.1 := hPS ▸ hI.pkAtSender (by rw [← hPS]; omega)
    simp only [h1, Bool.false_eq_true, ↓reduceIte, hpk, StateT.run_bind, liftM_stateT_run,
      StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
    exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ => (hck _).bind_left _
  by_cases h1 : tStar == 1
  · simp only [h1, ↓reduceIte, pure_bind]
    simpa [h1] using hrun defaultMlKemSeed
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact EvalDistEq.bind_right _ fun s₀ =>
      by simpa [h1] using hrun s₀

private theorem hop1_mlkemIndCca (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (A : RevealDhAdversary Sc Pt CKey) :
    𝒟[eagerCustomBranch D K kdf tStar (challKeyRandOnSome kdf) A].boolDist
      𝒟[eagerCustomBranch D K kdf tStar (challKeyReal kdf) A] =
      mlkemIndCcaAdvantage K (redMlKemCca D K kdf tStar A) := by
  rw [mlkemIndCcaAdvantage_eq_boolDist]
  let p : ProbComp (MlKemSeed × MlKemRand) := $ᵗ (MlKemSeed × MlKemRand)
  let bad : MlKemSeed × MlKemRand → Bool := fun z => (mlkemEncaps K (mlkemKeyGen K z.1).1 z.2).isNone
  let g : Bool → MlKemSeed × MlKemRand → ProbComp Bool := fun b z =>
    let kp := mlkemKeyGen K z.1
    match mlkemEncaps K kp.1 z.2 with
    | none => ($ᵗ Bool : ProbComp Bool)
    | some (ctStar, ssReal) => do
      let ss ← if b then ($ᵗ MlKemSS : ProbComp MlKemSS) else pure ssReal
      let decImpl : QueryImpl mlkemDecapsSpec ProbComp :=
        QueryImpl.mk fun ct => if ct == ctStar then pure none else pure (some (mlkemDecaps K kp.2 ct))
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + decImpl) (redMlKemCca D K kdf tStar A kp.1 ctStar ss)
  have hprod : ∀ (h : MlKemSeed × MlKemRand → ProbComp Bool),
      (do let s ← ($ᵗ MlKemSeed : ProbComp MlKemSeed); let m ← ($ᵗ MlKemRand : ProbComp
                                                               MlKemRand); h (s, m)) =ᵈ p >>= h :=
    fun h => EvalDistEq.trans
      (by simp only [bind_assoc, pure_bind]; exact EvalDistEq.rfl)
                                             ((evalDistEq_uniformSample_prod (α := MlKemSeed)
                                               (β := MlKemRand)).bind_left h).symm
  have hg : ∀ b, mlkemIndCcaBranch K b (redMlKemCca D K kdf tStar A) =ᵈ p >>= g b := fun b => by
    have hEq : mlkemIndCcaBranch K b (redMlKemCca D K kdf tStar A) =
        (do let s ← ($ᵗ MlKemSeed : ProbComp MlKemSeed); let m ← ($ᵗ MlKemRand : ProbComp MlKemRand); g b (s, m)) := by
      unfold mlkemIndCcaBranch
      dsimp only [g]
      exact bind_congr fun s => bind_congr fun m => by cases mlkemEncaps K (mlkemKeyGen K s).1 m <;> cases b <;> simp
    rw [hEq]
    exact hprod (g b)
  unfold eagerCustomBranch
  rw [(hprod (fun z => eagerInner D K kdf tStar (challKeyRandOnSome kdf) A z.1 z.2)).evalDist_eq,
      (hprod (fun z => eagerInner D K kdf tStar (challKeyReal kdf) A z.1 z.2)).evalDist_eq,
        (hg true).evalDist_eq, (hg false).evalDist_eq]
  refine boolDist_bind_eq_of_bad_eq p bad _ _ (g true) (g false) ?_ ?_
  · intro ⟨seedStar, mStar⟩ hbad
    have hnone : mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar = none := by
      simpa [bad, Option.isNone_iff_eq_none] using hbad
    exact ⟨(eagerInner_congr_challKey D K kdf tStar ht _ _ A seedStar mStar fun _ =>
      by simp [challKeyRandOnSome, challKeyReal, hnone]).evalDist_eq, by simp [g, hnone]⟩
  · intro ⟨seedStar, mStar⟩ hgood
    cases henc : mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar with
    | none => simp [bad, henc] at hgood
    | some pair =>
      rcases pair with ⟨ctStar, ssReal⟩; refine ⟨?_, ?_⟩
      · dsimp only [g]
        rw [henc]
        simp only [↓reduceIte]
        exact ((eagerInner_congr_challKey D K kdf tStar ht _ _ A seedStar mStar fun _ =>
          by simp [challKeyRandOnSome, challKeyRandAlways, henc]).trans
          ((eagerSs_eq_eagerRandAlways D K kdf tStar ht A seedStar mStar).symm.trans
            (EvalDistEq.bind_right _ fun ssStar =>
              (sim_redMlKemCca_eq_eagerInner D K kdf tStar ht A seedStar mStar ctStar ssReal ssStar
                henc).symm))).evalDist_eq
      · dsimp only [g]
        rw [henc]
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact ((eagerInner_congr_challKey D K kdf tStar ht _ _ A seedStar mStar fun _ =>
          by simp [challKeyReal, henc]).trans
          (sim_redMlKemCca_eq_eagerInner D K kdf tStar ht A seedStar mStar ctStar ssReal ssReal henc).symm).evalDist_eq

/-! ## 5. Hop 2 (Encapsulation-Failure `δ_mlkem` Gap) & Hop 3 (`SpqrKdfPrf`) -/

private theorem hop2_encapsFailure (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem)
    (A : RevealDhAdversary Sc Pt CKey) :
    𝒟[eagerCustomBranch D K kdf tStar (challKeyRandAlways kdf) A].boolDist
      𝒟[eagerCustomBranch D K kdf tStar (challKeyRandOnSome kdf) A] ≤ δ_mlkem := by
  let p : ProbComp (MlKemSeed × MlKemRand) := $ᵗ (MlKemSeed × MlKemRand)
  let bad : MlKemSeed × MlKemRand → Bool := fun z => (mlkemEncaps K (mlkemKeyGen K z.1).1 z.2).isNone
  have hprod : ∀ (h : MlKemSeed × MlKemRand → ProbComp Bool),
      (do let s ← ($ᵗ MlKemSeed : ProbComp MlKemSeed); let m ← ($ᵗ MlKemRand : ProbComp
                                                               MlKemRand); h (s, m)) =ᵈ p >>= h :=
    fun h => EvalDistEq.trans
      (by simp only [bind_assoc, pure_bind]; exact EvalDistEq.rfl)
                                             ((evalDistEq_uniformSample_prod (α := MlKemSeed)
                                               (β := MlKemRand)).bind_left h).symm
  unfold eagerCustomBranch
  rw [(hprod (fun z => eagerInner D K kdf tStar (challKeyRandAlways kdf) A z.1 z.2)).evalDist_eq,
      (hprod (fun z => eagerInner D K kdf tStar (challKeyRandOnSome kdf) A z.1 z.2)).evalDist_eq]
  refine le_trans (boolDist_bind_le_of_good p bad _ _ fun ⟨seedStar, mStar⟩ hgood => ?_) ?_
  · cases henc : mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar with
    | none => simp [bad, henc] at hgood
    | some _ =>
      exact (eagerInner_congr_challKey D K kdf tStar ht _ _ A seedStar mStar fun _ =>
        by simp [challKeyRandAlways, challKeyRandOnSome, henc]).evalDist_eq
  · rw [← bind_pure_comp, ← (hprod (fun z => pure (bad z))).evalDist_eq]
    exact mlkemEncaps_none_prob_le_delta K δ_mlkem hCorr

/-- `MACScheme.prfAdvantage` rewritten as `boolDist` between its `true` and `false` branches. -/
theorem prfAdvantage_eq_boolDist {Key Input Tag : Type} [SampleableType Key]
    [DecidableEq Input] [SampleableType Tag] (mac : MACScheme Key Input Tag)
    (B : MACScheme.PRFAdversary Input Tag) :
    mac.prfAdvantage B = 𝒟[mac.branch true B].boolDist 𝒟[mac.branch false B] := by
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
  unfold MACScheme.prfAdvantage MACScheme.prfGame MACScheme.branch
  congr 2
  exact bind_congr fun b =>
    by cases b <;> simp

/-- Unified PRF simulation coupling for `redSpqrKdfPrfImpl` across both `b = true` and `b = false`. -/
private theorem redSpqrKdfPrf_sim_eq [DecidableEq Pt] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (b : Bool)
    (key : MlKemSS) (k : HybridKey Sc) (A : RevealDhAdversary Sc Pt CKey) :
    let prfOuter :
      QueryImpl (unifSpec + MACScheme.prfSpec Pt CKey) (StateT (MACScheme.PRFState MlKemSS Pt CKey) ProbComp) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (MACScheme.PRFState MlKemSS Pt CKey) ProbComp) +
        MACScheme.prfEval (spqrKdfPrf kdf)
    (simulateQ prfOuter
      ((simulateQ (redSpqrKdfPrfImpl D K kdf tStar) A).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false })).run' { key, b } =ᵈ
    (simulateQ
      (lazyCustomImpl D K kdf tStar (if b then challKeyUnif else fun dh _ => pure (kdf dh key))) A).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false } := by
  intro prfOuter
  rw [simulateQ_run'_flatten]
  let Inv : RevealDhState Sc Pt × MACScheme.PRFState MlKemSS Pt CKey → Prop :=
    fun p => p.2.key = key ∧ p.2.b = b ∧ (b = true → usedEpochGe tStar p.1 = false → p.2.table = [])
  refine evalDistEq_simulateQ_run'_of_map _ _ Inv Prod.fst (fun t ⟨s, q⟩ ⟨hk, hb, htab⟩ => ?_)
    (fun t ⟨s, q⟩ ⟨hk, hb, htab⟩ => ?_) A ⟨rfl, rfl, fun _ _ => rfl⟩
  · dsimp only at hk hb htab; rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩ <;> intro z hz
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
        QueryImpl.add_apply_inl, liftM_stateT_run, simulateQ_bind, simulateQ_pure, simulateQ_query_apply,
        prfOuter, StateT.run_bind, StateT.run_pure, map_bind, map_pure, mem_support_bind_iff,
        mem_support_pure_iff] at hz
      rcases hz with ⟨w, hw, rfl⟩; have hw2 :=
                  mem_support_liftTarget_ofLift_run hw; exact ⟨hw2 ▸ hk, hw2 ▸ hb, fun hbt hu => hw2 ▸ htab hbt hu⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hk, hb, htab⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, prfOuter,
          simulateQ_stateT_liftProbTo, bind_map_left, map_bind, map_pure, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact ⟨hk, hb, fun hbt hu' => htab hbt (usedEpochGe_upd_false_imp hu')⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set, StateT.run_pure,
          pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz <;> rcases hz with rfl
      · exact ⟨hk, hb, htab⟩
      · exact ⟨hk, hb, fun hbt hu' => htab hbt (usedEpochGe_upd_false_imp hu')⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hk, hb, htab⟩
      · cases b
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, MACScheme.evalQuery,
            simulateQ_query_apply, QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, hb,
            map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact ⟨hk, hb, fun h => by cases h⟩
        · have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
          have hne : (s.base.epoch P + 1 != tStar) = false := by cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
          have heq : s.base.epoch P + 1 = tStar := by simpa [bne_iff_ne] using hne
          have hm := epoch_eq_max_of_canSend hcs
          have hnil : q.table = [] := htab rfl (by simp only [usedEpochGe, decide_eq_false_iff_not]; omega)
          simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
            prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, MACScheme.evalQuery,
            simulateQ_query_apply, QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, hb, hnil,
            List.lookup_nil, map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, _, _, rfl⟩; have hge :=
                      max_update_self_ge (epoch := s.base.epoch) (P := P) (n := s.base.epoch P + 1)
          exact ⟨hk, rfl, fun _ hu' =>
            by unfold usedEpochGe GameState.afterSend at hu'; simp only [decide_eq_false_iff_not] at hu'; omega⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hcr : s.base.canReceive P; · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure,
        simulateQ_pure, map_pure, mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hk, hb, htab⟩
      cases hm : s.base.lastMsg <;> simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
        mem_support_pure_iff] at hz <;> rcases hz with rfl
      · exact ⟨hk, hb, htab⟩
      · exact ⟨hk, hb, fun hbt hu' => htab hbt (usedEpochGe_upd_false_imp hu')⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split_ifs at hz <;> simp only [StateT.run_pure, simulateQ_pure, map_pure,
        mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact ⟨hk, hb, htab⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
        StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
          mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hk, hb, htab⟩
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
        QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hst : (s.base.st P).2 <;> simp only [hst, StateT.run_pure, simulateQ_pure, map_pure,
        mem_support_pure_iff] at hz
      · rcases hz with rfl; exact ⟨hk, hb, htab⟩
      · split_ifs at hz
        · cases hct : s.challCt <;> simp only [hct, StateT.run_pure, simulateQ_pure, map_pure,
            mem_support_pure_iff] at hz
          · rcases hz with rfl; exact ⟨hk, hb, htab⟩
          · split_ifs at hz <;> simp only [StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact ⟨hk, hb, htab⟩
        · simp only [StateT.run_pure, simulateQ_pure, map_pure,
            mem_support_pure_iff] at hz; rcases hz with rfl; exact ⟨hk, hb, htab⟩
  · dsimp only at hk hb htab; rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · simp [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl, lazyCustomImpl,
        revealDhCustomImpl, prfOuter]
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl, lazyCustomImpl,
        revealDhCustomImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
      · simp [h1]
      simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, prfOuter,
        simulateQ_stateT_liftProbTo, bind_map_left, map_bind, map_pure]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl, lazyCustomImpl,
        revealDhCustomImpl, liftCkaImpl_run, CryptoGames.CKA.sendWithAdversaryCoinsImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs <;> simp
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl, lazyCustomImpl,
        revealDhCustomImpl, lazyChallH, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind]
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
      · simp [h1]
      cases b
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, prfOuter,
          simulateQ_stateT_liftProbTo, bind_map_left, MACScheme.evalQuery, simulateQ_query_apply,
          QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, spqrKdfPrf, hk, hb, map_bind,
          map_pure]
        exact EvalDistEq.bind_right _ fun _ => by cases hst : (s.base.st P).2 <;> simp [hst,
                                                   hybridCkaScheme, mlkemEncapsTotal]
      · have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
        have hne : (s.base.epoch P + 1 != tStar) = false := by cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
        have heq : s.base.epoch P + 1 = tStar := by simpa [bne_iff_ne] using hne
        have hm := epoch_eq_max_of_canSend hcs
        have hnil : q.table = [] := htab rfl (by simp only [usedEpochGe, decide_eq_false_iff_not]; omega)
        simp only [h1, Bool.false_eq_true, ↓reduceIte, challKeyUnif, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
          prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, MACScheme.evalQuery,
          simulateQ_query_apply, QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, hb, hnil,
          List.lookup_nil, map_bind, map_pure]
        exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
          by cases hst : (s.base.st P).2 <;> simp [hst, hybridCkaScheme, mlkemEncapsTotal]
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl, lazyCustomImpl,
        revealDhCustomImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
      cases s.base.canReceive P <;> cases s.base.lastMsg <;> simp
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl, lazyCustomImpl,
        revealDhCustomImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs <;> simp
    · simp [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl, lazyCustomImpl,
        revealDhCustomImpl, revealDhExposureImpl]
    · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl, lazyCustomImpl,
        revealDhCustomImpl, revealDhProbeImpl, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get,
        pure_bind]
      cases (s.base.st P).2
      · simp only [StateT.run_pure, simulateQ_pure, map_pure]
        exact EvalDistEq.rfl
      · split_ifs
        · cases s.challCt
          · simp only [StateT.run_pure, simulateQ_pure, map_pure]
            exact EvalDistEq.rfl
          · dsimp only
            split_ifs <;> (simp only [StateT.run_pure, simulateQ_pure, map_pure]; exact EvalDistEq.rfl)
        · simp only [StateT.run_pure, simulateQ_pure, map_pure]
          exact EvalDistEq.rfl

private theorem hop3_spqrKdfPrf [DecidableEq Pt] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (A : RevealDhAdversary Sc Pt CKey) :
    𝒟[lazyCustomBranch D K kdf tStar challKeyUnif A].boolDist
      𝒟[lazyCustomBranch D K kdf tStar (challKeyRandAlways kdf) A] =
      (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf tStar A) := by
  rw [prfAdvantage_eq_boolDist]; have hne0 : (tStar == 0) = false := by
    simp
    omega
  have hbranch : ∀ b : Bool, (spqrKdfPrf kdf).branch b (redSpqrKdfPrf D K kdf tStar A) =ᵈ
      (do let key ← ($ᵗ MlKemSS : ProbComp MlKemSS); let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
          (simulateQ (lazyCustomImpl D K kdf tStar (if b then challKeyUnif else fun dh _ => pure (kdf dh key))) A).run'
            { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }) := fun b => by
    unfold MACScheme.branch redSpqrKdfPrf
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    refine EvalDistEq.bind_right _ fun key => ?_
    rw [simulateQ_stateT_liftProbTo]
    simp only [bind_map_left]
    exact EvalDistEq.bind_right _ fun k => redSpqrKdfPrf_sim_eq D K kdf tStar b key k A
  have hTrue : (spqrKdfPrf kdf).branch true (redSpqrKdfPrf D K kdf tStar A) =ᵈ
    lazyCustomBranch D K kdf tStar challKeyUnif A := by
    have h := hbranch true
    simp only [↓reduceIte] at h
    exact h.trans (evalDistEq_bind_const_sample _)
  have hFalse : (spqrKdfPrf kdf).branch false (redSpqrKdfPrf D K kdf tStar A) =ᵈ
    lazyCustomBranch D K kdf tStar (challKeyRandAlways kdf) A := by
    have h := hbranch false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    refine h.trans
      ((evalDistEq_bind_swap _ ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)) _).trans
        (EvalDistEq.bind_right _ fun k => ?_))
    exact eager_eq_lazy_revealDh_chall D K kdf tStar ht _ _ _ (fun _ _ _ hz => revealDh_usedEpochGe_send_std hz)
      (fun _ _ _ h1 => by simp only [lazyChallH, StateT.run_bind, StateT.run_get, pure_bind, h1,
                           ↓reduceIte, StateT.run_pure]; exact ⟨trivial, trivial⟩)
      (fun P s h1 => by
        have hne : (s.base.epoch P + 1 != tStar) = false := by cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
        have heq : s.base.epoch P + 1 = tStar := by simpa [bne_iff_ne] using hne
        refine ⟨?_, fun ssStar z hz => ?_⟩
        · simp only [lazyChallH, challKeyRandAlways, StateT.run_bind, StateT.run_get, pure_bind, h1,
            Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
            bind_assoc]
          exact evalDistEq_bind_swap ($ᵗ MlKemSS : ProbComp MlKemSS) ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)) _
        · simp only [lazyChallH, StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true,
            ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc,
            mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; unfold usedEpochGe GameState.afterSend
          have hge :=
            max_update_self_ge (epoch := s.base.epoch) (P := P)
              (n := s.base.epoch P + 1); simp only [decide_eq_true_eq]; omega) A k
  rw [hTrue.evalDist_eq, hFalse.evalDist_eq]

end IntermediateGames

/-! ## 6. Main Broken-DH / Post-Quantum Branch Theorems -/

section MainTheorems

variable {Sc Pt CKey : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Sc] [SampleableType CKey]

/-- **Main Broken-DH / Post-Quantum Branch Theorem (Single-Epoch, All `tStar : ℕ`):** -/
theorem revealDhAdvantage_le_pq (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (tStar : ℕ)
    (A : RevealDhAdversary Sc Pt CKey) :
    revealDhAdvantage D K kdf 1 tStar A ≤
      mlkemIndCcaAdvantage K (redMlKemCca D K kdf tStar A) +
      (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf tStar A) +
      δ_mlkem := by
  by_cases h0 : tStar = 0
  · subst h0
    rw [revealDhAdvantage_zero]
    exact bot_le
  · have ht : 1 ≤ tStar := by omega
    rw [revealDhAdvantage_eq_boolDist,
      ← (lazyCustomBranch_eq_revealDh D K kdf tStar true A).evalDist_eq,
      ← (lazyCustomBranch_eq_revealDh D K kdf tStar false A).evalDist_eq]
    have hEagReal := (eagerCustomBranch_eq_lazy D K kdf tStar ht (challKeyReal kdf) A).evalDist_eq
    have hEagRand := (eagerCustomBranch_eq_lazy D K kdf tStar ht (challKeyRandAlways kdf) A).evalDist_eq
    have htri := boolDist_triangle_three
      𝒟[lazyCustomBranch D K kdf tStar challKeyUnif A]
      𝒟[lazyCustomBranch D K kdf tStar (challKeyRandAlways kdf) A]
      𝒟[eagerCustomBranch D K kdf tStar (challKeyRandOnSome kdf) A]
      𝒟[eagerCustomBranch D K kdf tStar (challKeyReal kdf) A]
    rw [hop3_spqrKdfPrf D K kdf tStar ht A, ← hEagRand, hop1_mlkemIndCca D K kdf tStar ht A] at htri
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← hEagReal]
    calc _ ≤ (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf tStar A) +
              𝒟[eagerCustomBranch D K kdf tStar (challKeyRandAlways kdf) A].boolDist
                𝒟[eagerCustomBranch D K kdf tStar (challKeyRandOnSome kdf) A] +
              mlkemIndCcaAdvantage K (redMlKemCca D K kdf tStar A) := htri
      _ ≤ (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf tStar A) + δ_mlkem +
            mlkemIndCcaAdvantage K (redMlKemCca D K kdf tStar A) :=
          add_le_add_left (add_le_add_right (hop2_encapsFailure D K kdf tStar ht δ_mlkem hCorr A) _) _
      _ = _ := by ac_rfl

/-- **Passive CKA Specialization (Post-Quantum Branch).** -/
theorem hybridCkaAdvantage_le_pq (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (tStar : ℕ)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    CryptoGames.CKA.advantage (hybridCkaScheme D K kdf) 1 tStar A ≤
      mlkemIndCcaAdvantage K (redMlKemCca D K kdf tStar (liftToRevealDh A)) +
      (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf tStar (liftToRevealDh A)) +
      δ_mlkem := by
  rw [ckaAdvantage_eq_revealDhAdvantage_lift]
  exact revealDhAdvantage_le_pq D K kdf δ_mlkem hCorr tStar (liftToRevealDh A)

/-- **Concrete Signal SPQR V1 HKDF-SHA256 Broken-DH Corollary.** -/
theorem revealDhAdvantage_signalSpqrHybridKdf_le_pq
    (D : DHFun Sc Pt) (K : MlKem) (F : ShaState → Bytes → ShaState) (encPt : Pt → Bytes)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (tStar : ℕ)
    (A : RevealDhAdversary Sc Pt (BitVec 256)) :
    revealDhAdvantage D K (signalSpqrHybridKdf F encPt) 1 tStar A ≤
      mlkemIndCcaAdvantage K (redMlKemCca D K (signalSpqrHybridKdf F encPt) tStar A) +
      (spqrKdfPrf (signalSpqrHybridKdf F encPt)).prfAdvantage
        (redSpqrKdfPrf D K (signalSpqrHybridKdf F encPt) tStar A) +
      δ_mlkem :=
  revealDhAdvantage_le_pq D K (signalSpqrHybridKdf F encPt) δ_mlkem hCorr tStar A

/-- **Concrete Signal SPQR V1 Chain-Order HKDF Corollary.** -/
theorem revealDhAdvantage_signalSpqrChainOrderKdf_le_pq
    (D : DHFun Sc Pt) (K : MlKem) (F : ShaState → Bytes → ShaState) (encPt : Pt → Bytes)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (tStar : ℕ)
    (A : RevealDhAdversary Sc Pt (BitVec 256)) :
    revealDhAdvantage D K (signalSpqrChainOrderKdf F encPt) 1 tStar A ≤
      mlkemIndCcaAdvantage K (redMlKemCca D K (signalSpqrChainOrderKdf F encPt) tStar A) +
      (spqrKdfPrf (signalSpqrChainOrderKdf F encPt)).prfAdvantage
        (redSpqrKdfPrf D K (signalSpqrChainOrderKdf F encPt) tStar A) +
      δ_mlkem :=
  revealDhAdvantage_le_pq D K (signalSpqrChainOrderKdf F encPt) δ_mlkem hCorr tStar A

end MainTheorems

end Computational.Proofs.Hndl.Spqr.BrokenDhPqReduction
