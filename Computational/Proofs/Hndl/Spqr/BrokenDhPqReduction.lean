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

Even when ALL classical X25519 ratchet scalars are unconditionally exposed to the adversary via
`revealDh` and the adversary issues adaptive decapsulation probes via `probeDecaps`, an
uncorrupted SPQR ML-KEM-768 epoch produces an epoch key indistinguishable from uniform up to
`ε_mlkem_cca + ε_spqr_prf + δ_mlkem`.

Both reductions (`redMlKemCca` and `redSpqrKdfPrf`) are explicit, straight-line, non-rewinding
constructions with proved query bounds:
- `redSpqrKdfPrf` makes at most `1` PRF query (`redSpqrKdfPrf_at_most_one_query`);
- `redMlKemCca` makes at most `q_probe` decapsulation queries whenever `A` makes at most `q_probe`
  `probeDecaps` queries (`redMlKemCca_decaps_query_bound`), and `0` queries on passive CKA
  adversaries (`redMlKemCca_lift_zero_decaps_queries`).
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
   revealDhAdvantage_zero ckaAdvantage_eq_revealDhAdvantage_lift)

/-! ## 1. Shared Helpers and Lift Utilities -/

/-- All-zero placeholder 64-byte seed (never read when `tStar = 1`). -/
@[expose] def defaultMlKemSeed : MlKemSeed := List.Vector.replicate 64 0#8

/-- All-zero placeholder 2400-byte decapsulation key for `redMlKemCca`'s challenge-`dk*` slot. -/
@[expose] def defaultMlKemDk : MlKemDk := List.Vector.replicate 2400 0#8

/-- Lift a `ProbComp` into `OracleComp (unifSpec + S)` by forwarding uniform coins to `.inl`. -/
@[expose] def liftProbTo {ι : Type} {S : OracleSpec.{0, 0} ι} {α : Type} (p : ProbComp α) :
    OracleComp (unifSpec + S) α :=
  simulateQ (fun u => query (spec := unifSpec + S) (.inl u)) p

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

private theorem liftCkaImpl_run {Sc Pt ι : Type} {S : OracleSpec ι}
    (impl : QueryImpl S (StateT (GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp))
    (q : S.Domain) (s : RevealDhState Sc Pt) :
    (liftCkaImpl impl q).run s =
      (impl q).run s.base >>= fun z => pure (z.1, { s with base := z.2 }) := by
  simp [liftCkaImpl]

private theorem evalDistEq_bind_swap {α β γ : Type} (p : ProbComp α) (q : ProbComp β)
    (f : α → β → ProbComp γ) :
    (do let a ← p; let b ← q; f a b) =ᵈ (do let b ← q; let a ← p; f a b) := by
  let : MeasurableSpace γ := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap p q f)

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
  have hfun : (fun q => simulateQ (QueryImpl.ofLift unifSpec ProbComp + dec)
      (query (spec := unifSpec + S) (.inl q))) = QueryImpl.ofLift unifSpec ProbComp := by
    funext q
    rw [simulateQ_query_apply]
    rfl
  rw [hfun, simulateQ_ofLift_id]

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
    funext q
    rw [simulateQ_query_apply]
    rfl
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

/-! ## 2. Explicit Straight-Line Reductions `redMlKemCca` and `redSpqrKdfPrf` -/

section Reductions

variable {Sc Pt CKey : Type} [Zero Pt] [SampleableType Sc]

/-- Stateful oracle handler for `redMlKemCca` (`1 ≤ tStar`), simulating all 7 oracles of
`RevealDhSpec` (including unconditional classical `revealDh` and adaptive `probeDecaps`) against
the ML-KEM-768 IND-CCA oracle `mlkemDecapsSpec`. -/
@[expose] def redMlKemCcaImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (pkStar : MlKemPk) (ctStar : MlKemCt) (ssStar : MlKemSS) :
    QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) :=
  let cka := hybridCkaScheme D K kdf
  let liftU : QueryImpl unifSpec
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := fun u =>
    liftM (query (spec := unifSpec + mlkemDecapsSpec) (.inl u) : OracleComp (unifSpec + mlkemDecapsSpec) _)
  let sendH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := fun P => do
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
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := fun ⟨P, r⟩ => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar) then return none
    let out := cka.send (s.base.st P) r
    set ({ s with base := s.base.afterSend P out.1 out.2.1 } : RevealDhState Sc Pt)
    return some out.2
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := fun P => do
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
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := fun P => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canReceive P) then return none
    match s.base.lastMsg with
    | none => return none
    | some T =>
      set ({ s with base := s.base.afterReceive P (cka.receive (s.base.st P) T).1 } :
        RevealDhState Sc Pt)
      return some ()
  let corrH : QueryImpl (Party →ₒ Option (HybridState Sc Pt))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := fun P => do
    let s : RevealDhState Sc Pt ← get
    if s.base.allowCorr tStar || s.base.finished 1 tStar P then
      return some (s.base.st P)
    else
      return none
  let revDhH : QueryImpl (Party →ₒ CryptoGames.CKA.DDH.State Sc Pt)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := fun P => do
    let s : RevealDhState Sc Pt ← get
    return (s.base.st P).1
  let probeH : QueryImpl ((Party × HybridMsg Pt) →ₒ Option CKey)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + mlkemDecapsSpec))) := fun ⟨P, T⟩ => do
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

/-- Stateful oracle handler for `redSpqrKdfPrf`: identical to `revealDhOracleImpl` except at
challenge epoch `tStar`, where the epoch key is obtained from a single `MACScheme.evalQuery`
call on the classical DH shared secret `dh*`. -/
@[expose] def redSpqrKdfPrfImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) :
    QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) :=
  let cka := hybridCkaScheme D K kdf
  let liftU : QueryImpl unifSpec
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := fun u =>
    liftM (query (spec := unifSpec + MACScheme.prfSpec Pt CKey) (.inl u) : OracleComp (unifSpec + MACScheme.prfSpec Pt CKey) _)
  let sendH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := fun P => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canSend P) || s.base.epoch P + 1 == tStar then return none
    let r ← liftM (liftProbTo (S := MACScheme.prfSpec Pt CKey)
      ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)))
    let out := cka.send (s.base.st P) r
    set ({ s with base := s.base.afterSend P out.1 out.2.1 } : RevealDhState Sc Pt)
    return some out.2
  let sendAdvH : QueryImpl ((Party × HybridCoins Sc) →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := fun ⟨P, r⟩ => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar) then return none
    let out := cka.send (s.base.st P) r
    set ({ s with base := s.base.afterSend P out.1 out.2.1 } : RevealDhState Sc Pt)
    return some out.2
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := fun P => do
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
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := fun P => do
    let s : RevealDhState Sc Pt ← get
    if !(s.base.canReceive P) then return none
    match s.base.lastMsg with
    | none => return none
    | some T =>
      set ({ s with base := s.base.afterReceive P (cka.receive (s.base.st P) T).1 } :
        RevealDhState Sc Pt)
      return some ()
  let corrH : QueryImpl (Party →ₒ Option (HybridState Sc Pt))
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := fun P => do
    let s : RevealDhState Sc Pt ← get
    if s.base.allowCorr tStar || s.base.finished 1 tStar P then
      return some (s.base.st P)
    else
      return none
  let revDhH : QueryImpl (Party →ₒ CryptoGames.CKA.DDH.State Sc Pt)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := fun P => do
    let s : RevealDhState Sc Pt ← get
    return (s.base.st P).1
  let probeH : QueryImpl ((Party × HybridMsg Pt) →ₒ Option CKey)
      (StateT (RevealDhState Sc Pt) (OracleComp (unifSpec + MACScheme.prfSpec Pt CKey))) := fun ⟨P, T⟩ => do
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
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inl,
          liftM_stateT_run]
        rw [isQueryBoundP_query_bind]
        exact ⟨Or.inl (by simp), fun _ => by simp⟩
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
        · simp [h1]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (decide (2 ≤ tStar) && (s.base.epoch P + 1 == tStar - 1)) = true
          · simp only [h2, ↓reduceIte, StateT.run_bind, liftM_stateT_run, StateT.run_set, pure_bind,
              bind_assoc]
            exact (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := 0) fun _ _ =>
              (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := 0) fun _ _ => by simp).mono (by omega)).mono (by omega)
          · simp only [h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, pure_bind, bind_assoc]
            exact (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := 0) fun _ _ => by simp).mono (by omega)
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true <;>
          simp [h1]
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
        · simp [h1]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, pure_bind, bind_assoc]
          exact (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := 0) fun _ _ =>
            (OracleComp.isQueryBoundP_bind (isQueryBoundP_liftProbTo _ 0) (m := 0) fun _ _ => by simp).mono (by omega)).mono (by omega)
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
        cases s.base.canReceive P <;> cases s.base.lastMsg <;> simp
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;> simp [h1]
      · simp [isProbeQuery, redMlKemCcaImpl]
      · simp only [isProbeQuery, ↓reduceIte, redMlKemCcaImpl, QueryImpl.add_apply_inr,
          StateT.run_bind, StateT.run_get, pure_bind]
        cases (s.base.st P).2 with
        | ek _ => simp
        | dk _ =>
          by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
          · simp only [hch, ↓reduceIte]
            cases s.challCt with
            | none => simp
            | some ct =>
              by_cases heq : (T.2.2 == ct) = true
              · simp [heq]
              · simp only [heq, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
                  bind_assoc, pure_bind, mlkemDecapsQuery]
                rw [isQueryBoundP_query_bind]
                refine ⟨Or.inr (by omega), fun ssOpt => ?_⟩
                cases ssOpt <;> simp
          · simp [hch]
    have hrun : ∀ s : RevealDhState Sc Pt,
        OracleComp.IsQueryBoundP
          ((simulateQ (redMlKemCcaImpl D K kdf tStar pkStar ctStar ssStar) A).run' s)
          (fun q => q.isRight) q_probe := fun s => by
      rw [StateT.run'_eq]; exact (OracleComp.isQueryBound_map_iff _ _ _ _ _).mpr (OracleComp.IsQueryBoundP.simulateQ_run_StateT_of_step hA hstep s)
    have hb1 : OracleComp.IsQueryBoundP
        (liftProbTo (S := mlkemDecapsSpec) ($ᵗ Sc : ProbComp Sc)) (fun q => q.isRight) 0 :=
      isQueryBoundP_liftProbTo _ 0
    exact (OracleComp.isQueryBoundP_bind hb1 (m := q_probe) fun x₀ _ => by
      by_cases h1 : tStar == 1
      · simp only [h1, ↓reduceIte, pure_bind]
        exact hrun _
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, pure_bind]
        have hb2 : OracleComp.IsQueryBoundP
            (liftProbTo (S := mlkemDecapsSpec) ($ᵗ MlKemSeed : ProbComp MlKemSeed))
            (fun q => q.isRight) 0 := isQueryBoundP_liftProbTo _ 0
        exact (OracleComp.isQueryBoundP_bind hb2 (m := q_probe) fun s₀ _ =>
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
      change OracleComp.IsQueryBoundP (query (spec := unifSpec + RevealDhSpec Sc Pt CKey) (.inl u)
        >>= fun r => simulateQ _ (k r)) _ 0
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun r => by simpa [isProbeQuery] using ih r⟩
    | inr c =>
      change OracleComp.IsQueryBoundP (query (spec := unifSpec + RevealDhSpec Sc Pt CKey)
        (.inr (.inl (.inl c))) >>= fun r => simulateQ _ (k r)) _ 0
      rw [isQueryBoundP_query_bind]
      exact ⟨Or.inl (by simp [isProbeQuery]), fun r => by simpa [isProbeQuery] using ih r⟩

/-- On any passive `CKA.Adversary`, `redMlKemCca` makes `0` decapsulation queries (so it is in
fact an IND-CPA reduction!). -/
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
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have htPos : 1 ≤ tStar := by
      have : tStar ≠ 0 := by simpa using h0
      omega
    have haux : ∀ {α : Type} (oa : OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) α)
        (s : RevealDhState Sc Pt),
        OracleComp.IsQueryBoundP ((simulateQ (redSpqrKdfPrfImpl D K kdf tStar) oa).run s)
          (fun q => q.isRight) (if usedEpochGe tStar s then 0 else 1) := by
      intro α oa
      induction oa using OracleComp.inductionOn with
      | pure a => intro s; simp
      | query_bind t k ih =>
        intro s
        simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
        change OracleComp.IsQueryBoundP
          (((redSpqrKdfPrfImpl D K kdf tStar t).run s) >>= fun p =>
            (simulateQ (redSpqrKdfPrfImpl D K kdf tStar) (k p.1)).run p.2) _ _
        rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
        · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inl, liftM_stateT_run, bind_assoc,
            pure_bind]
          rw [isQueryBoundP_query_bind]
          exact ⟨Or.inl (by simp), fun r => ih r s⟩
        · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
            exact ih none s
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
            have hcs : s.base.canSend P = true := by
              cases h : s.base.canSend P <;> simp_all
            have hne : s.base.epoch P + 1 ≠ tStar := by
              intro heq; simp [heq] at h1
            have hmax := epoch_eq_max_of_canSend hcs
            exact (OracleComp.isQueryBoundP_bind
              (isQueryBoundP_liftProbTo (S := MACScheme.prfSpec Pt CKey)
                ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)) 0)
              (m := if usedEpochGe tStar s = true then 0 else 1)
              fun r _ => by
                let out := (hybridCkaScheme D K kdf).send (s.base.st P) r
                have hused : usedEpochGe tStar
                    ({ s with base := s.base.afterSend P out.1 out.2.1 } : RevealDhState Sc Pt) =
                    usedEpochGe tStar s := by
                  unfold usedEpochGe GameState.afterSend
                  dsimp only
                  by_cases hge : tStar ≤ max (s.base.epoch .A) (s.base.epoch .B)
                  · have hge' := max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) (b := tStar)
                      hge (Nat.le_succ _)
                    simp [hge, hge']
                  · have hlt' := max_update_eq_of_le (epoch := s.base.epoch) (P := P) (n := s.base.epoch P + 1) (b := tStar)
                      (by omega) (by omega)
                    simp [hge, Nat.not_le.mpr hlt']
                rw [← hused]
                exact ih _ _).mono (by omega)
        · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
            exact ih none s
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind]
            have hle : s.base.epoch P + 1 + 2 ≤ tStar := by
              by_contra hlt; simp [hlt] at h1
            let out := (hybridCkaScheme D K kdf).send (s.base.st P) r
            have hused : usedEpochGe tStar
                ({ s with base := s.base.afterSend P out.1 out.2.1 } : RevealDhState Sc Pt) =
                usedEpochGe tStar s := by
              unfold usedEpochGe GameState.afterSend
              dsimp only
              by_cases hge : tStar ≤ max (s.base.epoch .A) (s.base.epoch .B)
              · have hge' := max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) (b := tStar)
                  hge (Nat.le_succ _)
                simp [hge, hge']
              · have hlt' := max_update_eq_of_le (epoch := s.base.epoch) (P := P) (n := s.base.epoch P + 1) (b := tStar)
                  (by omega) (by omega)
                simp [hge, Nat.not_le.mpr hlt']
            rw [← hused]
            exact ih _ _
        · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
            exact ih none s
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
            have hcs : s.base.canSend P = true := by
              cases h : s.base.canSend P <;> simp_all
            have heq : s.base.epoch P + 1 = tStar := by
              have hne : (s.base.epoch P + 1 != tStar) = false := by
                cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
              simpa [bne_iff_ne] using hne
            have hmax := epoch_eq_max_of_canSend hcs
            have hnotUsed : usedEpochGe tStar s = false := by
              unfold usedEpochGe; simp; omega
            rw [hnotUsed]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact (OracleComp.isQueryBoundP_bind
              (isQueryBoundP_liftProbTo (S := MACScheme.prfSpec Pt CKey)
                ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)) 0)
              (m := 1) fun r _ => by
                change OracleComp.IsQueryBoundP
                  ((query (spec := unifSpec + MACScheme.prfSpec Pt CKey)
                    (.inr ((dhScheme D).send (s.base.st P).1 r.1).2.2) :
                    OracleComp (unifSpec + MACScheme.prfSpec Pt CKey) CKey) >>= fun I => _) _ 1
                rw [isQueryBoundP_query_bind]
                refine ⟨Or.inr (by omega), fun I => ?_⟩
                let out := (hybridCkaScheme D K kdf).send (s.base.st P) r
                have hused' : usedEpochGe tStar
                    ({ base := s.base.afterSend P out.1 out.2.1,
                       challCt := some out.2.1.2.2 } : RevealDhState Sc Pt) = true := by
                  unfold usedEpochGe GameState.afterSend
                  dsimp only
                  have hge := max_update_self_ge (epoch := s.base.epoch) (P := P)
                    (n := s.base.epoch P + 1)
                  simp; omega
                have hih := ih (some (out.2.1, I))
                  { base := s.base.afterSend P out.1 out.2.1,
                    challCt := some out.2.1.2.2 }
                rw [hused'] at hih
                exact hih).mono (by omega)
        · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind]
          cases hcr : s.base.canReceive P
          · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
            exact ih none s
          · cases hm : s.base.lastMsg
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
              exact ih none s
            · rename_i T
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                StateT.run_set, StateT.run_pure, pure_bind]
              let rcv := ((hybridCkaScheme D K kdf).receive (s.base.st P) T).1
              have hused : usedEpochGe tStar
                  ({ s with base := s.base.afterReceive P rcv } : RevealDhState Sc Pt) =
                  usedEpochGe tStar s := by
                unfold usedEpochGe GameState.afterReceive
                dsimp only
                have hcrEq : s.base.epoch P.other = s.base.epoch P + 1 := by
                  simpa [GameState.canReceive] using hcr
                have hleOther := epoch_other_le_max (epoch := s.base.epoch) P
                by_cases hge : tStar ≤ max (s.base.epoch .A) (s.base.epoch .B)
                · have hge' := max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) (b := tStar)
                    hge (Nat.le_succ _)
                  simp [hge, hge']
                · have hlt' := max_update_eq_of_le (epoch := s.base.epoch) (P := P) (n := s.base.epoch P + 1) (b := tStar)
                    (by omega) (by omega)
                  simp [hge, Nat.not_le.mpr hlt']
              rw [← hused]
              exact ih _ _
        · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih _ s
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih _ s
        · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
          exact ih _ s
        · simp only [redSpqrKdfPrfImpl, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get,
            pure_bind]
          cases (s.base.st P).2 with
          | ek _ => simp only [StateT.run_pure, pure_bind]; exact ih none s
          | dk _ =>
            by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
            · simp only [hch, ↓reduceIte]
              cases s.challCt with
              | none => simp only [StateT.run_pure, pure_bind]; exact ih none s
              | some ct =>
                by_cases heq : (T.2.2 == ct) = true
                · simp only [heq, ↓reduceIte, StateT.run_pure, pure_bind]; exact ih none s
                · simp only [heq, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
                  exact ih _ s
            · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
              exact ih _ s
    have hb0 : OracleComp.IsQueryBoundP
        (liftProbTo (S := MACScheme.prfSpec Pt CKey) ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)))
        (fun q => q.isRight) 0 := isQueryBoundP_liftProbTo _ 0
    exact (OracleComp.isQueryBoundP_bind hb0 (m := 1) fun k _ => by
      change OracleComp.IsQueryBoundP
        (Prod.fst <$> (simulateQ (redSpqrKdfPrfImpl D K kdf tStar) A).run
          { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }) _ 1
      refine (OracleComp.isQueryBound_map_iff _ _ _ _ _).mpr ?_
      have hinit : usedEpochGe tStar
          ({ base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false } :
            RevealDhState Sc Pt) = false := by
        unfold usedEpochGe CryptoGames.CKA.initState
        simp; omega
      have h := haux A { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }
      rw [hinit] at h
      exact h).mono (by omega)

end Reductions

/-! ## 3. Parameterized Lazy vs Eager Challenge Games -/

section IntermediateGames

variable {Sc Pt CKey : Type} [Zero Pt] [SampleableType Sc]

/-- Lazy `revealDh` oracle implementation parameterized by a custom challenge-key generator
`challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey`. -/
private def lazyCustomImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey) :
    QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey) (StateT (RevealDhState Sc Pt) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) ProbComp) := fun P => do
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
  let corrH : QueryImpl (Party →ₒ Option (HybridState Sc Pt))
      (StateT (RevealDhState Sc Pt) ProbComp) :=
    liftCkaImpl (CryptoGames.CKA.corrImpl (State := HybridState Sc Pt) (Msg := HybridMsg Pt) 1 tStar)
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RevealDhState Sc Pt) ProbComp)
  + ((liftCkaImpl (CryptoGames.CKA.sendImpl cka tStar)
      + liftCkaImpl (CryptoGames.CKA.sendWithAdversaryCoinsImpl cka tStar)
      + challH
      + liftCkaImpl (CryptoGames.CKA.receiveImpl cka)
      + corrH)
    + (revealDhExposureImpl (Sc := Sc) (Pt := Pt))
    + revealDhProbeImpl D K kdf tStar)

/-- Eager-`mStar` variant (seed still lazy): replaces `r.2.2` in `chall-P` with `mStar`. -/
private def eagerMImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey) (mStar : MlKemRand) :
    QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey) (StateT (RevealDhState Sc Pt) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) ProbComp) := fun P => do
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
  let corrH : QueryImpl (Party →ₒ Option (HybridState Sc Pt))
      (StateT (RevealDhState Sc Pt) ProbComp) :=
    liftCkaImpl (CryptoGames.CKA.corrImpl (State := HybridState Sc Pt) (Msg := HybridMsg Pt) 1 tStar)
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RevealDhState Sc Pt) ProbComp)
  + ((liftCkaImpl (CryptoGames.CKA.sendImpl cka tStar)
      + liftCkaImpl (CryptoGames.CKA.sendWithAdversaryCoinsImpl cka tStar)
      + challH
      + liftCkaImpl (CryptoGames.CKA.receiveImpl cka)
      + corrH)
    + (revealDhExposureImpl (Sc := Sc) (Pt := Pt))
    + revealDhProbeImpl D K kdf tStar)

/-- Fully eager `(seedStar, mStar)` variant: for `tStar ≥ 2`, `send-P` at epoch `tStar - 1`
consumes `seedStar` as `r.2.1`, and `chall-P` at epoch `tStar` consumes `mStar` as `r.2.2`. -/
private def eagerBothImpl (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (seedStar : MlKemSeed) (mStar : MlKemRand) :
    QueryImpl (unifSpec + RevealDhSpec Sc Pt CKey) (StateT (RevealDhState Sc Pt) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  let sendH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) ProbComp) := fun P => do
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
  let challH : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) ProbComp) := fun P => do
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
  let corrH : QueryImpl (Party →ₒ Option (HybridState Sc Pt))
      (StateT (RevealDhState Sc Pt) ProbComp) :=
    liftCkaImpl (CryptoGames.CKA.corrImpl (State := HybridState Sc Pt) (Msg := HybridMsg Pt) 1 tStar)
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RevealDhState Sc Pt) ProbComp)
  + ((sendH
      + liftCkaImpl (CryptoGames.CKA.sendWithAdversaryCoinsImpl cka tStar)
      + challH
      + liftCkaImpl (CryptoGames.CKA.receiveImpl cka)
      + corrH)
    + (revealDhExposureImpl (Sc := Sc) (Pt := Pt))
    + revealDhProbeImpl D K kdf tStar)

/-- Run the lazy custom game. -/
private def lazyCustomBranch (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) : ProbComp Bool := do
  let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
  (simulateQ (lazyCustomImpl D K kdf tStar challKey) A).run'
    { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }

/-- Run the eager `(seedStar, mStar)` custom game conditioned on `(seedStar, mStar)`. -/
private def eagerInner (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) (seedStar : MlKemSeed) (mStar : MlKemRand) : ProbComp Bool := do
  let x₀ ← ($ᵗ Sc : ProbComp Sc)
  let initK ← if tStar == 1 then pure (x₀, seedStar) else do
    let s₀ ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
    pure (x₀, s₀)
  (simulateQ (eagerBothImpl D K kdf tStar challKey seedStar mStar) A).run'
    { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false }

/-- Run the eager `(seedStar, mStar)` custom game over uniform `(seedStar, mStar)`. -/
private def eagerCustomBranch (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) : ProbComp Bool := do
  let seedStar ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
  let mStar ← ($ᵗ MlKemRand : ProbComp MlKemRand)
  eagerInner D K kdf tStar challKey A seedStar mStar

/-- The four challenge-key modes of the 3-hop PQ proof. -/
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

/-- `lazyCustomBranch (challKeyReal kdf) =ᵈ revealDhBranch ... false`. -/
private theorem lazyCustomBranch_real_eq [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (A : RevealDhAdversary Sc Pt CKey) :
    lazyCustomBranch D K kdf tStar (challKeyReal kdf) A =ᵈ
      revealDhBranch D K kdf 1 tStar false A := by
  unfold lazyCustomBranch revealDhBranch
  refine EvalDistEq.bind_right _ fun k => ?_
  refine evalDistEq_simulateQ_run'_of_map _ _ (fun s => s.base.b = false) id
    (fun t s hb => ?_) (fun t s hb => ?_) A rfl
  · rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · intro z hz
      simp only [lazyCustomImpl, QueryImpl.add_apply_inl] at hz
      rw [mem_support_liftTarget_ofLift_run hz]; exact hb
    · intro z hz
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact hb
    · intro z hz
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get,
        pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
        rcases hz with rfl <;> exact hb
    · intro z hz
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hb
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, challKeyReal, StateT.run_bind,
          liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
          mem_support_bind_iff, mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact hb
    · intro z hz
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hcr : s.base.canReceive P <;> simp only [hcr, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
      · rcases hz with rfl; exact hb
      · cases hm : s.base.lastMsg <;> simp only [hm, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;> rcases hz with rfl <;>
          exact hb
    · intro z hz
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
        rcases hz with rfl <;> exact hb
    · intro z hz
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact hb
    · intro z hz
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, revealDhProbeImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      cases hst : (s.base.st P).2 <;> simp only [hst, StateT.run_pure, mem_support_pure_iff] at hz
      · rcases hz with rfl; exact hb
      · by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
        · simp only [hch, ↓reduceIte] at hz
          cases hct : s.challCt <;> simp only [hct, StateT.run_pure, mem_support_pure_iff] at hz
          · rcases hz with rfl; exact hb
          · rename_i ct
            by_cases heq : (T.2.2 == ct) = true <;>
              simp only [heq, ↓reduceIte, Bool.false_eq_true, StateT.run_pure,
                mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact hb
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hb
  · rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · simp [lazyCustomImpl]
    · simp [lazyCustomImpl, revealDhOracleImpl]
    · simp [lazyCustomImpl, revealDhOracleImpl]
    · simp only [id_eq, lazyCustomImpl, revealDhOracleImpl, revealDhChallImpl, challKeyReal,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
        pure_bind]
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, hb, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_bind, map_pure]
        refine EvalDistEq.bind_right _ fun r => ?_
        cases hst : (s.base.st P).2 <;> simp [hst, hybridCkaScheme, mlkemEncapsTotal]
    · simp [lazyCustomImpl, revealDhOracleImpl]
    · simp [lazyCustomImpl, revealDhOracleImpl]
    · simp [lazyCustomImpl, revealDhOracleImpl]
    · simp [lazyCustomImpl, revealDhOracleImpl]

/-- `lazyCustomBranch challKeyUnif =ᵈ revealDhBranch ... true`. -/
private theorem lazyCustomBranch_unif_eq [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ)
    (A : RevealDhAdversary Sc Pt CKey) :
    lazyCustomBranch D K kdf tStar challKeyUnif A =ᵈ
      revealDhBranch D K kdf 1 tStar true A := by
  unfold lazyCustomBranch revealDhBranch
  refine EvalDistEq.bind_right _ fun k => ?_
  let φ : RevealDhState Sc Pt → RevealDhState Sc Pt :=
    fun s => { s with base := { s.base with b := true } }
  refine evalDistEq_simulateQ_run'_of_map _ _ (fun _ => True) φ
    (fun _ _ _ _ _ => trivial) (fun t s _ => ?_) A trivial
  rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
  · exact liftTarget_ofLift_map φ u s
  · simp only [lazyCustomImpl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl,
      QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    have hcsEq : (φ s).base.canSend P = s.base.canSend P := rfl
    have hepEq : (φ s).base.epoch P = s.base.epoch P := rfl
    rw [hcsEq, hepEq]
    by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
    · simp [h1, φ]
    · simp [h1, φ, GameState.afterSend]
  · simp only [lazyCustomImpl, revealDhOracleImpl, liftCkaImpl_run,
      CryptoGames.CKA.sendWithAdversaryCoinsImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      StateT.run_bind, StateT.run_get, pure_bind]
    have hcsEq : (φ s).base.canSend P = s.base.canSend P := rfl
    have hepEq : (φ s).base.epoch P = s.base.epoch P := rfl
    rw [hcsEq, hepEq]
    by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true <;>
      simp [h1, φ, GameState.afterSend]
  · simp only [lazyCustomImpl, revealDhOracleImpl, revealDhChallImpl, challKeyUnif,
      QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    have hcsEq : (φ s).base.canSend P = s.base.canSend P := rfl
    have hepEq : (φ s).base.epoch P = s.base.epoch P := rfl
    rw [hcsEq, hepEq]
    by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
    · simp [h1, φ]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
        StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_bind, map_pure, φ]
      refine EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun I' => ?_
      cases hst : (s.base.st P).2 <;> simp [hst, hybridCkaScheme, mlkemEncapsTotal, GameState.afterSend]
  · simp only [lazyCustomImpl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl,
      QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    have hcrEq : (φ s).base.canReceive P = s.base.canReceive P := rfl
    have hmEq : (φ s).base.lastMsg = s.base.lastMsg := rfl
    rw [hcrEq, hmEq]
    cases hcr : s.base.canReceive P
    · simp [φ]
    · cases hm : s.base.lastMsg
      · simp [φ]
      · simp [φ, GameState.afterReceive]
  · simp only [lazyCustomImpl, revealDhOracleImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl,
      QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    have haEq : (φ s).base.allowCorr tStar = s.base.allowCorr tStar := rfl
    have hfEq : (φ s).base.finished 1 tStar P = s.base.finished 1 tStar P := rfl
    rw [haEq, hfEq]
    by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;> simp [h1, φ]
  · simp [lazyCustomImpl, revealDhOracleImpl, revealDhExposureImpl, φ]
  · simp only [lazyCustomImpl, revealDhOracleImpl, revealDhProbeImpl, QueryImpl.add_apply_inr,
      StateT.run_bind, StateT.run_get, pure_bind, φ]
    cases hst : (s.base.st P).2 with
    | ek _ => simp
    | dk _ =>
      by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
      · simp only [hch, ↓reduceIte]
        cases hct : s.challCt with
        | none => simp [hct]
        | some ct =>
          by_cases heq : (T.2.2 == ct) = true <;> simp [hct, heq, hybridCkaScheme, hst]
      · simp [hch, hybridCkaScheme, hst]

/-- Step 1 of eager-vs-lazy: pre-sampling `mStar` is distributionally identical to sampling it
lazily inside `chall-P`. -/
private theorem eagerM_eq_lazyCustom (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) (k : HybridKey Sc) :
    (do
        let mStar ← ($ᵗ MlKemRand : ProbComp MlKemRand)
        (simulateQ (eagerMImpl D K kdf tStar challKey mStar) A).run'
          { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }) =ᵈ
      (simulateQ (lazyCustomImpl D K kdf tStar challKey) A).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false } := by
  refine eager_eq_lazy_single_use
    (lazyCustomImpl D K kdf tStar challKey)
    (eagerMImpl D K kdf tStar challKey)
    (usedEpochGe tStar)
    (fun mStar t s hu => ?_)
    (fun t s hu => ?_)
    A _ (by unfold usedEpochGe CryptoGames.CKA.initState; simp; omega)
  · have hge : tStar ≤ max (s.base.epoch .A) (s.base.epoch .B) := by
      simpa [usedEpochGe] using hu
    rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inl] at hz
      rw [mem_support_liftTarget_ofLift_run hz]; exact hu
    · refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩
        simpa [usedEpochGe, GameState.afterSend] using
          max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
    · refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get,
        pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl
        simpa [usedEpochGe, GameState.afterSend] using
          max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
    · have href : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true := by
        cases hcs : s.base.canSend P
        · simp
        · have hm := epoch_eq_max_of_canSend hcs
          simp only [Bool.not_true, Bool.false_or, bne_iff_ne]
          omega
      refine ⟨?_, fun z hz => ?_⟩
      · simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, href, ↓reduceIte]
      · simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, href, ↓reduceIte, StateT.run_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
    · refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hcr : s.base.canReceive P <;> simp only [hcr, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
      · rcases hz with rfl; exact hu
      · cases hm : s.base.lastMsg <;> simp only [hm, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hu
        · rcases hz with rfl
          simpa [usedEpochGe, GameState.afterReceive] using
            max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
    · refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
        rcases hz with rfl <;> exact hu
    · refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact hu
    · refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, revealDhProbeImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      cases hst : (s.base.st P).2 <;> simp only [hst, StateT.run_pure, mem_support_pure_iff] at hz
      · rcases hz with rfl; exact hu
      · by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
        · simp only [hch, ↓reduceIte] at hz
          cases hct : s.challCt <;> simp only [hct, StateT.run_pure, mem_support_pure_iff] at hz
          · rcases hz with rfl; exact hu
          · rename_i ct
            by_cases heq : (T.2.2 == ct) = true <;>
              simp only [heq, ↓reduceIte, Bool.false_eq_true, StateT.run_pure,
                mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact hu
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
  · have hlt : max (s.base.epoch .A) (s.base.epoch .B) < tStar := by
      have : ¬(tStar ≤ max (s.base.epoch .A) (s.base.epoch .B)) := by simpa [usedEpochGe] using hu
      omega
    rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · left; intro _; refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inl] at hz
      rw [mem_support_liftTarget_ofLift_run hz]; exact hu
    · left; intro _; refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, rfl⟩
        have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
        have hne : s.base.epoch P + 1 ≠ tStar := by intro heq; simp [heq] at h1
        have hm := epoch_eq_max_of_canSend hcs
        have hlt' := max_update_eq_of_le (P := P) (n := s.base.epoch P + 1) hlt (by omega)
        simp [usedEpochGe, GameState.afterSend, Nat.not_le.mpr hlt']
    · left; intro _; refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get,
        pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl
        have hle : s.base.epoch P + 1 + 2 ≤ tStar := by by_contra h; simp [h] at h1
        have hlt' := max_update_eq_of_le (P := P) (n := s.base.epoch P + 1) hlt (by omega)
        simp [usedEpochGe, GameState.afterSend, Nat.not_le.mpr hlt']
    · by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
      · left; intro mStar
        refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte, StateT.run_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · right
        have heq : s.base.epoch P + 1 = tStar := by
          have hne : (s.base.epoch P + 1 != tStar) = false := by
            cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
          simpa [bne_iff_ne] using hne
        refine ⟨?_, fun mStar z hz => ?_⟩
        · simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true, ↓reduceIte,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc]
          refine EvalDistEq.trans ?_
            ((evalDistEq_uniformSample_hybridCoins (Sc := Sc)).bind_left _).symm
          simp only [bind_assoc, pure_bind]
          refine (evalDistEq_bind_swap ($ᵗ MlKemRand : ProbComp MlKemRand)
              ($ᵗ Sc : ProbComp Sc) _).trans ?_
          refine EvalDistEq.bind_right _ fun x => ?_
          exact evalDistEq_bind_swap ($ᵗ MlKemRand : ProbComp MlKemRand)
              ($ᵗ MlKemSeed : ProbComp MlKemSeed) _
        · simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true, ↓reduceIte,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, _, _, _, _, rfl⟩
          unfold usedEpochGe GameState.afterSend
          dsimp only
          have hge := max_update_self_ge (epoch := s.base.epoch) (P := P) (n := s.base.epoch P + 1)
          simp; omega
    · left; intro _; refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hcr : s.base.canReceive P <;> simp only [hcr, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
      · rcases hz with rfl; exact hu
      · cases hm : s.base.lastMsg <;> simp only [hm, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hu
        · rcases hz with rfl
          have hcrEq : s.base.epoch P.other = s.base.epoch P + 1 := by
            simpa [GameState.canReceive] using hcr
          have hleOther := epoch_other_le_max (epoch := s.base.epoch) P
          have hlt' := max_update_eq_of_le (P := P) (n := s.base.epoch P + 1) hlt (by omega)
          simp [usedEpochGe, GameState.afterReceive, Nat.not_le.mpr hlt']
    · left; intro _; refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
        rcases hz with rfl <;> exact hu
    · left; intro _; refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact hu
    · left; intro _; refine ⟨by simp only [eagerMImpl, lazyCustomImpl, QueryImpl.add_apply_inr], fun z hz => ?_⟩
      simp only [lazyCustomImpl, QueryImpl.add_apply_inr, revealDhProbeImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      cases hst : (s.base.st P).2 <;> simp only [hst, StateT.run_pure, mem_support_pure_iff] at hz
      · rcases hz with rfl; exact hu
      · by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
        · simp only [hch, ↓reduceIte] at hz
          cases hct : s.challCt <;> simp only [hct, StateT.run_pure, mem_support_pure_iff] at hz
          · rcases hz with rfl; exact hu
          · rename_i ct
            by_cases heq : (T.2.2 == ct) = true <;>
              simp only [heq, ↓reduceIte, Bool.false_eq_true, StateT.run_pure,
                mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact hu
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu

/-- Step 2 of eager-vs-lazy (for `2 ≤ tStar`): pre-sampling `seedStar` is distributionally
identical to sampling it lazily inside `send-P` at epoch `tStar - 1`. -/
private theorem eagerBoth_eq_eagerM (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht2 : 2 ≤ tStar)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) (k : HybridKey Sc) (mStar : MlKemRand) :
    (do
        let seedStar ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
        (simulateQ (eagerBothImpl D K kdf tStar challKey seedStar mStar) A).run'
          { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }) =ᵈ
      (simulateQ (eagerMImpl D K kdf tStar challKey mStar) A).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false } := by
  refine eager_eq_lazy_single_use
    (eagerMImpl D K kdf tStar challKey mStar)
    (fun seedStar => eagerBothImpl D K kdf tStar challKey seedStar mStar)
    (usedEpochGe (tStar - 1))
    (fun seedStar t s hu => ?_)
    (fun t s hu => ?_)
    A _ (by unfold usedEpochGe CryptoGames.CKA.initState; simp; omega)
  · have hge : tStar - 1 ≤ max (s.base.epoch .A) (s.base.epoch .B) := by
      simpa [usedEpochGe] using hu
    rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inl] at hz
      rw [mem_support_liftTarget_ofLift_run hz]; exact hu
    · refine ⟨?_, fun z hz => ?_⟩
      · simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
        · have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
          have hm := epoch_eq_max_of_canSend hcs
          have hne : (s.base.epoch P + 1 == tStar - 1) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          simp only [h1, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
      · simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          simpa [usedEpochGe, GameState.afterSend] using
            max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
    · refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get,
        pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl
        simpa [usedEpochGe, GameState.afterSend] using
          max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
    · refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨_, _, _, _, _, _, rfl⟩
        simpa [usedEpochGe, GameState.afterSend] using
          max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
    · refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hcr : s.base.canReceive P <;> simp only [hcr, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
      · rcases hz with rfl; exact hu
      · cases hm : s.base.lastMsg <;> simp only [hm, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hu
        · rcases hz with rfl
          simpa [usedEpochGe, GameState.afterReceive] using
            max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
    · refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
        rcases hz with rfl <;> exact hu
    · refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact hu
    · refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inr, revealDhProbeImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      cases hst : (s.base.st P).2 <;> simp only [hst, StateT.run_pure, mem_support_pure_iff] at hz
      · rcases hz with rfl; exact hu
      · by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
        · simp only [hch, ↓reduceIte] at hz
          cases hct : s.challCt <;> simp only [hct, StateT.run_pure, mem_support_pure_iff] at hz
          · rcases hz with rfl; exact hu
          · rename_i ct
            by_cases heq : (T.2.2 == ct) = true <;>
              simp only [heq, ↓reduceIte, Bool.false_eq_true, StateT.run_pure,
                mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact hu
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
  · have hlt : max (s.base.epoch .A) (s.base.epoch .B) < tStar - 1 := by
      have : ¬(tStar - 1 ≤ max (s.base.epoch .A) (s.base.epoch .B)) := by
        simpa [usedEpochGe] using hu
      omega
    rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · left; intro _; refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inl] at hz
      rw [mem_support_liftTarget_ofLift_run hz]; exact hu
    · by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
      · left; intro seedStar
        refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte, StateT.run_pure],
          fun z hz => ?_⟩
        simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · by_cases h2 : (s.base.epoch P + 1 == tStar - 1) = true
        · right
          have heq : s.base.epoch P + 1 = tStar - 1 := by simpa using h2
          refine ⟨?_, fun seedStar z hz => ?_⟩
          · simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind,
              h1, h2, ht2, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc]
            refine EvalDistEq.trans ?_
              ((evalDistEq_uniformSample_hybridCoins (Sc := Sc)).bind_left _).symm
            simp only [bind_assoc, pure_bind]
            exact evalDistEq_bind_swap ($ᵗ MlKemSeed : ProbComp MlKemSeed)
                ($ᵗ Sc : ProbComp Sc) _
          · simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind, h1, h2, ht2, decide_true, Bool.true_and,
              Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
              bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, _, _, rfl⟩
            unfold usedEpochGe GameState.afterSend
            dsimp only
            have hge := max_update_self_ge (epoch := s.base.epoch) (P := P)
              (n := s.base.epoch P + 1)
            simp; omega
        · left; intro seedStar
          refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_bind,
            StateT.run_get, pure_bind, h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc], fun z hz => ?_⟩
          simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl,
            CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind, h1,
            Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
            bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
          have hm := epoch_eq_max_of_canSend hcs
          have hne : s.base.epoch P + 1 ≠ tStar - 1 := by
            intro heq; simp [heq] at h2
          have hlt' := max_update_eq_of_le (P := P) (n := s.base.epoch P + 1) hlt (by omega)
          simp [usedEpochGe, GameState.afterSend, Nat.not_le.mpr hlt']
    · left; intro _; refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get,
        pure_bind] at hz
      by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl
        have hle : s.base.epoch P + 1 + 2 ≤ tStar := by by_contra h; simp [h] at h1
        have hlt' := max_update_eq_of_le (P := P) (n := s.base.epoch P + 1) hlt (by omega)
        simp [usedEpochGe, GameState.afterSend, Nat.not_le.mpr hlt']
    · left; intro _; refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      have hne : (s.base.epoch P + 1 != tStar) = true := by
        have hleP : s.base.epoch P ≤ max (s.base.epoch .A) (s.base.epoch .B) := by
          cases P <;> simp
        simp only [bne_iff_ne]; omega
      simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind, hne, Bool.or_true, ↓reduceIte, StateT.run_pure,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact hu
    · left; intro _; refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hcr : s.base.canReceive P <;> simp only [hcr, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
      · rcases hz with rfl; exact hu
      · cases hm : s.base.lastMsg <;> simp only [hm, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hu
        · rcases hz with rfl
          have hcrEq : s.base.epoch P.other = s.base.epoch P + 1 := by
            simpa [GameState.canReceive] using hcr
          have hleOther := epoch_other_le_max (epoch := s.base.epoch) P
          have hlt' := max_update_eq_of_le (P := P) (n := s.base.epoch P + 1) hlt (by omega)
          simp [usedEpochGe, GameState.afterReceive, Nat.not_le.mpr hlt']
    · left; intro _; refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
        CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;>
        simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
        rcases hz with rfl <;> exact hu
    · left; intro _; refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact hu
    · left; intro _; refine ⟨by simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr], fun z hz => ?_⟩
      simp only [eagerMImpl, QueryImpl.add_apply_inr, revealDhProbeImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hz
      cases hst : (s.base.st P).2 <;> simp only [hst, StateT.run_pure, mem_support_pure_iff] at hz
      · rcases hz with rfl; exact hu
      · by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
        · simp only [hch, ↓reduceIte] at hz
          cases hct : s.challCt <;> simp only [hct, StateT.run_pure, mem_support_pure_iff] at hz
          · rcases hz with rfl; exact hu
          · rename_i ct
            by_cases heq : (T.2.2 == ct) = true <;>
              simp only [heq, ↓reduceIte, Bool.false_eq_true, StateT.run_pure,
                mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact hu
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu

/-- Combined eager-vs-lazy equivalence for ANY `challKey` and `1 ≤ tStar`: pre-sampling
`(seedStar, mStar)` produces the exact same output distribution as the lazy game. -/
private theorem eagerCustomBranch_eq_lazy (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) :
    eagerCustomBranch D K kdf tStar challKey A =ᵈ
      lazyCustomBranch D K kdf tStar challKey A := by
  unfold eagerCustomBranch eagerInner lazyCustomBranch
  by_cases h1 : tStar = 1
  · subst h1
    have hEqImpl : ∀ sS mS,
        eagerBothImpl D K kdf 1 challKey sS mS = eagerMImpl D K kdf 1 challKey mS := by
      intro sS mS
      funext t
      rcases t with _ | (((((P | _) | _) | _) | _) | _) | _
      · rfl
      · apply StateT.ext; intro s
        simp only [eagerBothImpl, eagerMImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          liftCkaImpl_run, CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases hc : (!(s.base.canSend P) || s.base.epoch P + 1 == 1) = true
        · simp only [hc, ↓reduceIte, StateT.run_pure, pure_bind]
        · have h21 : decide (2 ≤ 1) = false := rfl
          simp only [hc, h21, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    simp only [beq_self_eq_true, ↓reduceIte, pure_bind, hEqImpl]
    refine (EvalDistEq.bind_right _ fun sS =>
      evalDistEq_bind_swap _ _ _).trans ?_
    refine (evalDistEq_bind_swap _ _ _).trans ?_
    refine EvalDistEq.trans ?_
      ((evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed)).bind_left _).symm
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.bind_right _ fun x₀ => EvalDistEq.bind_right _ fun sS =>
      eagerM_eq_lazyCustom D K kdf 1 (le_refl 1) challKey A (x₀, sS)
  · have ht2 : 2 ≤ tStar := by omega
    have hne1 : (tStar == 1) = false := by simp [h1]
    simp only [hne1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine EvalDistEq.trans ?_
      ((evalDistEq_uniformSample_prod (α := Sc) (β := MlKemSeed)).bind_left _).symm
    simp only [bind_assoc, pure_bind]
    refine (EvalDistEq.bind_right _ fun sS =>
      evalDistEq_bind_swap _ _ _).trans ?_
    refine (evalDistEq_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun x₀ => ?_
    refine (EvalDistEq.bind_right _ fun sS =>
      evalDistEq_bind_swap _ _ _).trans ?_
    refine (evalDistEq_bind_swap _ _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun s₀ =>
      evalDistEq_bind_swap _ _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun s₀ =>
      EvalDistEq.bind_right _ fun mS =>
        eagerBoth_eq_eagerM D K kdf tStar ht2 challKey A (x₀, s₀) mS).trans ?_
    exact EvalDistEq.bind_right _ fun s₀ =>
      eagerM_eq_lazyCustom D K kdf tStar ht challKey A (x₀, s₀)

/-! ## 4. Challenge-KEM Tracking Invariant and Hop 1 (ML-KEM-768 IND-CCA) -/

/-- Tracking invariant for `eagerBothImpl` at fixed `(seedStar, mStar)`:
guarantees that the challenge sender holds `.ek pkStar` at epoch `tStar - 1`, the challenge
receiver holds `.dk dkStar` whenever `isChallengeDkParty` holds, and `challCt` (once set)
matches `mlkemEncaps K pkStar mStar`. -/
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
  ctMatch : ∀ ct, s.challCt = some ct →
    ct = ctOpt.getD defaultMlKemCt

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

private theorem not_isChallengeDkParty_of_canSend {State Msg : Type} {s : GameState State Msg}
    {tStar : ℕ} {P : Party} (hcs : s.canSend P = true) :
    isChallengeDkParty tStar s.epoch P = false := by
  unfold isChallengeDkParty
  by_cases ht : 1 ≤ tStar
  · by_cases hP : P = (Party.senderOf tStar).other
    · by_cases he : s.epoch P = tStar - 1
      · simp only [GameState.canSend, Bool.and_eq_true] at hcs
        have hS : (Party.senderOf tStar).sendsIn tStar = true :=
          (party_sendsIn_iff_eq_senderOf _ _).mpr rfl
        have hR : (Party.senderOf tStar).other.sendsIn tStar = false := by
          rw [party_other_sendsIn, hS]; rfl
        have hstep : s.epoch P + 1 = tStar := by omega
        have h2 := hcs.2
        rw [hstep, hP] at h2
        exact absurd h2 (by rw [hR]; decide)
      · simp [he]
    · simp [hP]
  · simp [ht]

private theorem not_isChallengeDkParty_of_corr {State Msg : Type} {s : GameState State Msg}
    {tStar : ℕ} {P : Party} (hc : (s.allowCorr tStar || s.finished 1 tStar P) = true) :
    isChallengeDkParty tStar s.epoch P = false := by
  unfold isChallengeDkParty
  by_cases ht : 1 ≤ tStar
  · by_cases hP : P = (Party.senderOf tStar).other
    · by_cases he : s.epoch P = tStar - 1
      · simp only [Bool.or_eq_true, GameState.allowCorr, GameState.finished,
          decide_eq_true_eq] at hc
        have hleP : s.epoch P ≤ max (s.epoch .A) (s.epoch .B) := by cases P <;> simp
        omega
      · simp [he]
    · simp [hP]
  · simp [ht]

private theorem not_isChallengeDkParty_afterReceive {epoch : Party → ℕ}
    (hPP : PingPongInv epoch) {tStar : ℕ} {P : Party}
    (hcr : (epoch P.other == epoch P + 1) = true) :
    isChallengeDkParty tStar (Function.update epoch P (epoch P + 1)) P = false := by
  unfold isChallengeDkParty
  by_cases ht : 1 ≤ tStar
  · by_cases hP : P = (Party.senderOf tStar).other
    · by_cases he : epoch P + 1 = tStar - 1
      · have ht2 : 2 ≤ tStar := by omega
        have hR := senderOf_other_sendsIn_pred ht2
        have hns := not_sendsIn_of_canReceive hPP hcr
        rw [he, hP] at hns
        exact absurd hns (by rw [hR]; decide)
      · simp [he]
    · simp [hP]
  · simp [ht]

omit [SampleableType Sc] in
private theorem kemTrackInv_init (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (seedStar : MlKemSeed) (ctOpt : Option MlKemCt)
    (x₀ : Sc) (s₀ : MlKemSeed) :
    let initK := if tStar = 1 then (x₀, seedStar) else (x₀, s₀)
    KemTrackInv tStar (mlkemKeyGen K seedStar).1 (mlkemKeyGen K seedStar).2 ctOpt
      { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false } := by
  dsimp only
  refine ⟨pingPongInv_init, roleInv_init D K kdf _, ?_, ?_, ?_, ?_⟩
  · intro he
    have h1 : tStar = 1 := by simp [CryptoGames.CKA.initState] at he; omega
    subst h1
    simp [CryptoGames.CKA.initState, Party.senderOf, hybridCkaScheme]
  · intro ht2 he _; simp [CryptoGames.CKA.initState] at he; omega
  · intro he
    have h1 : tStar = 1 := by simp [CryptoGames.CKA.initState] at he; omega
    subst h1
    simp [CryptoGames.CKA.initState, Party.senderOf, hybridCkaScheme]
  · intro ct hct; simp at hct

private theorem kemTrackInv_preserved (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (challKey : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (seedStar : MlKemSeed) (mStar : MlKemRand) :
    let kp := mlkemKeyGen K seedStar
    let ctOpt := Prod.fst <$> mlkemEncaps K kp.1 mStar
    ∀ t s, KemTrackInv tStar kp.1 kp.2 ctOpt s →
      ∀ z ∈ support ((eagerBothImpl D K kdf tStar challKey seedStar mStar t).run s),
        KemTrackInv tStar kp.1 kp.2 ctOpt z.2 := by
  intro kp ctOpt t s hI z hz
  have hS_ne_R : Party.senderOf tStar ≠ (Party.senderOf tStar).other := by
    cases Party.senderOf tStar <;> decide
  rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
  · simp only [eagerBothImpl, QueryImpl.add_apply_inl] at hz
    rw [mem_support_liftTarget_ofLift_run hz]; exact hI
  · simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      StateT.run_bind, StateT.run_get, pure_bind] at hz
    by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
      rcases hz with rfl; exact hI
    · have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
      have hcsAnd : s.base.epoch P = s.base.epoch P.other ∧ P.sendsIn (s.base.epoch P + 1) = true := by
        simpa [GameState.canSend] using hcs
      by_cases h2 : (decide (2 ≤ tStar) && (s.base.epoch P + 1 == tStar - 1)) = true
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨x, _, m, _, rfl⟩
        have ht2 : 2 ≤ tStar := by simp at h2; exact h2.1
        have heq : s.base.epoch P + 1 = tStar - 1 := by simp at h2; exact h2.2
        have hPR : P = (Party.senderOf tStar).other :=
          eq_senderOf_other_of_sendsIn_pred ht2 (heq ▸ hcsAnd.2)
        subst hPR
        refine ⟨pingPongInv_afterSend hI.pp hcs, roleInv_afterSend D K kdf hI.role hcs _,
          ?_, ?_, ?_, hI.ctMatch⟩
        · intro _
          simp [GameState.afterSend, hybridCkaScheme, kp]
        · intro _ _ _
          refine ⟨_, rfl, ?_⟩
          simp [hybridCkaScheme, kp]
        · intro heS
          simp only [GameState.afterSend, Function.update_of_ne hS_ne_R] at heS ⊢
          have : s.base.epoch (Party.senderOf tStar).other.other = s.base.epoch (Party.senderOf tStar) := by
            simp
          omega
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        rcases hz with ⟨r, _, rfl⟩
        have hnotPred : ¬(2 ≤ tStar ∧ s.base.epoch P + 1 = tStar - 1) := by
          intro hc; simp [hc.1, hc.2] at h2
        have hnePred : s.base.epoch P + 1 ≠ tStar - 1 := by
          intro heq
          have : 2 ≤ tStar := by omega
          exact hnotPred ⟨this, heq⟩
        refine ⟨pingPongInv_afterSend hI.pp hcs, roleInv_afterSend D K kdf hI.role hcs _,
          ?_, ?_, ?_, hI.ctMatch⟩
        · intro heR
          by_cases hPR : P = (Party.senderOf tStar).other
          · subst hPR; simp [GameState.afterSend] at heR; exact absurd heR hnePred
          · simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hPR)] at heR ⊢
            exact hI.dkAtRecv heR
        · intro ht2 heR heS
          by_cases hPR : P = (Party.senderOf tStar).other
          · subst hPR; simp [GameState.afterSend] at heR; exact absurd heR hnePred
          · have hPS : P = Party.senderOf tStar := by
              cases P <;> cases hS : Party.senderOf tStar <;> simp_all
            subst hPS
            simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hS_ne_R),
              Function.update_self] at heR heS
            omega
        · intro heS
          by_cases hPS : P = Party.senderOf tStar
          · subst hPS; simp [GameState.afterSend] at heS; exact absurd heS hnePred
          · simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hPS)] at heS ⊢
            exact hI.pkAtSender heS
  · simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
      CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
    by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact hI
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
      rcases hz with rfl
      have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
      have hle : s.base.epoch P + 1 + 2 ≤ tStar := by by_contra h; simp [h] at h1
      have hcsEq : s.base.epoch P = s.base.epoch P.other :=
        ((by simpa [GameState.canSend] using hcs : _ ∧ _)).1
      refine ⟨pingPongInv_afterSend hI.pp hcs, roleInv_afterSend D K kdf hI.role hcs _,
        ?_, ?_, ?_, hI.ctMatch⟩
      · intro heR
        by_cases hPR : P = (Party.senderOf tStar).other
        · subst hPR; simp [GameState.afterSend] at heR; omega
        · simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hPR)] at heR ⊢
          exact hI.dkAtRecv heR
      · intro ht2 heR heS
        by_cases hPR : P = (Party.senderOf tStar).other
        · subst hPR; simp [GameState.afterSend] at heR; omega
        · have hPS : P = Party.senderOf tStar := by
            cases P <;> cases hS : Party.senderOf tStar <;> simp_all
          subst hPS
          simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hS_ne_R)] at heR
          omega
      · intro heS
        by_cases hPS : P = Party.senderOf tStar
        · subst hPS; simp [GameState.afterSend] at heS; omega
        · simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hPS)] at heS ⊢
          exact hI.pkAtSender heS
  · simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      StateT.run_bind, StateT.run_get, pure_bind] at hz
    by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
      rcases hz with rfl; exact hI
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
        StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
        mem_support_pure_iff] at hz
      rcases hz with ⟨x, _, seedNext, _, _, _, rfl⟩
      have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
      have heq : s.base.epoch P + 1 = tStar := by
        have hne : (s.base.epoch P + 1 != tStar) = false := by
          cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
        simpa [bne_iff_ne] using hne
      have hPS : P = Party.senderOf tStar := by
        have hsends : P.sendsIn (s.base.epoch P + 1) = true :=
          ((by simpa [GameState.canSend] using hcs : _ ∧ _)).2
        rw [heq] at hsends
        exact (party_sendsIn_iff_eq_senderOf P tStar).mp hsends
      subst hPS
      have hpk : (s.base.st (Party.senderOf tStar)).2 = .ek kp.1 := hI.pkAtSender (by omega)
      have hrole : RoleInv
          (Function.update s.base.st (Party.senderOf tStar)
            (((dhScheme D).send (s.base.st (Party.senderOf tStar)).1 x).1,
              .dk (mlkemKeyGen K seedNext).2))
          (Function.update s.base.epoch (Party.senderOf tStar)
            (s.base.epoch (Party.senderOf tStar) + 1)) := by
        have hr := roleInv_afterSend D K kdf hI.role hcs (x, (seedNext, mStar))
        simpa [hybridCkaScheme] using hr
      refine ⟨pingPongInv_afterSend hI.pp hcs, hrole, ?_, ?_, ?_, ?_⟩
      · intro heR
        simp only [GameState.afterSend, Function.update_of_ne (Ne.symm hS_ne_R)] at heR ⊢
        exact hI.dkAtRecv heR
      · intro _ _ heS
        simp only [GameState.afterSend, Function.update_self] at heS; omega
      · intro heS
        simp only [GameState.afterSend, Function.update_self] at heS; omega
      · intro ct hct
        simp only [Option.some.injEq] at hct
        rw [← hct, hpk]
        cases henc : mlkemEncaps K kp.1 mStar <;> simp [ctOpt, henc]
  · simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
      CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
    cases hcr : s.base.canReceive P
    · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hz
      rcases hz with rfl; exact hI
    · cases hm : s.base.lastMsg
      · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
          pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl; exact hI
      · rename_i T
        simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        rcases hz with rfl
        have hcrEq : s.base.epoch P.other = s.base.epoch P + 1 := by
          simpa [GameState.canReceive] using hcr
        refine ⟨pingPongInv_afterReceive hI.pp hcr, roleInv_afterReceive D K kdf hI.pp hI.role hcr T,
          ?_, ?_, ?_, hI.ctMatch⟩
        · intro heR
          by_cases hPR : P = (Party.senderOf tStar).other
          · subst hPR
            simp only [GameState.afterReceive, Function.update_self] at heR
            have hnot := not_isChallengeDkParty_afterReceive hI.pp (tStar := tStar) hcr
            simp [isChallengeDkParty, ht, heR] at hnot
          · simp only [GameState.afterReceive, Function.update_of_ne (Ne.symm hPR)] at heR ⊢
            exact hI.dkAtRecv heR
        · intro ht2 heR heS
          by_cases hPR : P = (Party.senderOf tStar).other
          · subst hPR
            simp only [GameState.afterReceive, Function.update_self] at heR
            have hnot := not_isChallengeDkParty_afterReceive hI.pp (tStar := tStar) hcr
            simp [isChallengeDkParty, ht, heR] at hnot
          · have hPS : P = Party.senderOf tStar := by
              cases P <;> cases hS : Party.senderOf tStar <;> simp_all
            subst hPS
            simp only [GameState.afterReceive, Function.update_self,
              Function.update_of_ne (Ne.symm hS_ne_R)] at heR heS
            omega
        · intro heS
          by_cases hPS : P = Party.senderOf tStar
          · subst hPS
            simp only [GameState.afterReceive, Function.update_self] at heS ⊢
            have ht2 : 2 ≤ tStar := by omega
            have heR : s.base.epoch (Party.senderOf tStar).other = tStar - 1 := by omega
            obtain ⟨T', hT', hpk'⟩ := hI.pkInTransit ht2 heR (by omega)
            rw [hm] at hT'
            have hTeq : T' = T := Option.some.inj hT'.symm
            simp [hybridCkaScheme, ← hTeq, hpk']
          · simp only [GameState.afterReceive, Function.update_of_ne (Ne.symm hPS)] at heS ⊢
            exact hI.pkAtSender heS
  · simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
      CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
    by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;>
      simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
      rcases hz with rfl <;> exact hI
  · simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
      mem_support_pure_iff] at hz
    rcases hz with rfl; exact hI
  · simp only [eagerBothImpl, QueryImpl.add_apply_inr, revealDhProbeImpl, StateT.run_bind,
      StateT.run_get, pure_bind] at hz
    cases hst : (s.base.st P).2 <;> simp only [hst, StateT.run_pure, mem_support_pure_iff] at hz
    · rcases hz with rfl; exact hI
    · by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
      · simp only [hch, ↓reduceIte] at hz
        cases hct : s.challCt <;> simp only [hct, StateT.run_pure, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hI
        · rename_i ct
          by_cases heq : (T.2.2 == ct) = true <;>
            simp only [heq, ↓reduceIte, Bool.false_eq_true, StateT.run_pure,
              mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact hI
      · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hI

/-- Coupling relation between `redMlKemCca`'s state `s_red` and `eagerBothImpl`'s state `s_real`
when `mlkemEncaps K pkStar mStar = some (ctStar, ssReal)`. -/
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
    {ctStar : MlKemCt} {s_red s_real : RevealDhState Sc Pt}
    (hR : RedRel tStar pkStar dkStar ctStar s_red s_real) {P : Party}
    (hnot : isChallengeDkParty tStar s_real.base.epoch P = false) :
    s_red.base.st P = s_real.base.st P :=
  Prod.ext (hR.dhEq P) (hR.kemEqOfNotCh P hnot)

/-- Core simulation coupling for Hop 1: for any fixed `(seedStar, mStar)` with
`mlkemEncaps K pkStar mStar = some (ctStar, ssReal)` and any `ssStar : MlKemSS`, simulating
`redMlKemCca pkStar ctStar ssStar` under the ML-KEM IND-CCA decapsulation oracle gives the exact
same distribution as `eagerInner` with constant challenge secret `fun dh _ => pure (kdf dh ssStar)`. -/
private theorem sim_redMlKemCca_eq_eagerInner (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar) (A : RevealDhAdversary Sc Pt CKey)
    (seedStar : MlKemSeed) (mStar : MlKemRand) (ctStar : MlKemCt) (ssReal ssStar : MlKemSS)
    (henc : mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar = some (ctStar, ssReal)) :
    let kp := mlkemKeyGen K seedStar
    let decImpl : QueryImpl mlkemDecapsSpec ProbComp := fun ct =>
      if ct == ctStar then pure none else pure (some (mlkemDecaps K kp.2 ct))
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + decImpl)
      (redMlKemCca D K kdf tStar A kp.1 ctStar ssStar) =ᵈ
      eagerInner D K kdf tStar (fun dh _ => pure (kdf dh ssStar)) A seedStar mStar := by
  intro kp decImpl
  let outer : QueryImpl (unifSpec + mlkemDecapsSpec) ProbComp :=
    QueryImpl.ofLift unifSpec ProbComp + decImpl
  have hne0 : (tStar == 0) = false := by simp; omega
  unfold redMlKemCca eagerInner
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_liftProbTo]
  refine EvalDistEq.bind_right _ fun x₀ => ?_
  have hcouple : ∀ (s₀ : MlKemSeed),
      let initRed : RevealDhState Sc Pt :=
        if tStar == 1 then
          { base := { b := false, st := fun P => match P with
                | .A => ((dhScheme D).initA x₀, .ek kp.1)
                | .B => ((dhScheme D).initB x₀, .dk defaultMlKemDk) } }
        else
          { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) (x₀, s₀) false }
      let initK := if tStar == 1 then (x₀, seedStar) else (x₀, s₀)
      let initReal : RevealDhState Sc Pt :=
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false }
      simulateQ outer
        ((simulateQ (redMlKemCcaImpl D K kdf tStar kp.1 ctStar ssStar) A).run' initRed) =ᵈ
        (simulateQ (eagerBothImpl D K kdf tStar (fun dh _ => pure (kdf dh ssStar))
          seedStar mStar) A).run' initReal := by
    intro s₀ initRed initK initReal
    rw [QueryImpl.simulateQ_mapStateTBase_run']
    have hctOpt : Prod.fst <$> mlkemEncaps K kp.1 mStar = some ctStar := by simp [kp, henc]
    have hinitInv : KemTrackInv tStar kp.1 kp.2 (some ctStar) initReal := by
      have h := kemTrackInv_init D K kdf tStar ht seedStar (some ctStar) x₀ s₀
      by_cases h1 : tStar = 1 <;> simpa [initReal, initK, kp, h1] using h
    have hinitRel : RedRel tStar kp.1 kp.2 ctStar initRed initReal := by
      refine ⟨hinitInv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases h1 : tStar == 1 <;> simp [initRed, initReal, h1, CryptoGames.CKA.initState]
      · by_cases h1 : tStar == 1 <;> simp [initRed, initReal, h1, CryptoGames.CKA.initState]
      · by_cases h1 : tStar == 1 <;> simp [initRed, initReal, h1]
      · by_cases h1 : tStar == 1 <;> simp [initRed, h1, CryptoGames.CKA.initState]
      · simp [initReal, CryptoGames.CKA.initState]
      · intro P
        by_cases h1 : tStar == 1
        · cases P <;> simp [initRed, initReal, initK, h1, CryptoGames.CKA.initState, hybridCkaScheme]
        · simp [initRed, initReal, initK, h1]
      · intro P hnot
        by_cases h1 : tStar == 1
        · have ht1 : tStar = 1 := by simpa using h1
          subst ht1
          cases P
          · simp [initRed, initReal, initK, CryptoGames.CKA.initState, hybridCkaScheme, kp]
          · simp [isChallengeDkParty, initReal, CryptoGames.CKA.initState, Party.senderOf] at hnot
        · simp [initRed, initReal, initK, h1]
      · intro P hch
        by_cases h1 : tStar == 1
        · have ht1 : tStar = 1 := by simpa using h1
          subst ht1
          cases P
          · simp [isChallengeDkParty, initReal, CryptoGames.CKA.initState, Party.senderOf] at hch
          · simp [initRed]
        · have ht2 : 2 ≤ tStar := by
            have : tStar ≠ 1 := by simpa using h1
            omega
          simp [isChallengeDkParty, initReal, CryptoGames.CKA.initState] at hch
          omega
    refine evalDistEq_simulateQ_run'_of_rel _ _ (RedRel tStar kp.1 kp.2 ctStar)
      (fun t s₁ s₂ hR k₁ k₂ hk => ?_) A hinitRel
    have hcanSendEq : ∀ P, s₁.base.canSend P = s₂.base.canSend P := fun P => by
      simp [GameState.canSend, hR.epochEq]
    have hcanRecvEq : ∀ P, s₁.base.canReceive P = s₂.base.canReceive P := fun P => by
      simp [GameState.canReceive, hR.epochEq]
    have hallowEq : s₁.base.allowCorr tStar = s₂.base.allowCorr tStar := by
      simp [GameState.allowCorr, hR.epochEq]
    have hfinEq : ∀ P, s₁.base.finished 1 tStar P = s₂.base.finished 1 tStar P := fun P => by
      simp [GameState.finished, hR.epochEq]
    have hpres : ∀ z ∈ support ((eagerBothImpl D K kdf tStar
        (fun dh _ => pure (kdf dh ssStar)) seedStar mStar t).run s₂),
        KemTrackInv tStar kp.1 kp.2 (some ctStar) z.2 := fun z hz => by
      have h := kemTrackInv_preserved D K kdf tStar ht (fun dh _ => pure (kdf dh ssStar))
        seedStar mStar t s₂ (hctOpt ▸ hR.inv) z hz
      exact hctOpt ▸ h
    have hS_ne_R : Party.senderOf tStar ≠ (Party.senderOf tStar).other := by
      cases Party.senderOf tStar <;> decide
    rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        QueryImpl.add_apply_inl, liftM_stateT_run, simulateQ_bind,
        simulateQ_pure, simulateQ_query_apply, outer, bind_assoc, pure_bind]
      exact EvalDistEq.bind_right _ fun a => hk a s₁ s₂ hR
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
        pure_bind, hcanSendEq, hR.epochEq]
      by_cases h1 : (!(s₂.base.canSend P) || s₂.base.epoch P + 1 == tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
        exact hk none s₁ s₂ hR
      · have hcs : s₂.base.canSend P = true := by cases h : s₂.base.canSend P <;> simp_all
        have hnotCh : isChallengeDkParty tStar s₂.base.epoch P = false :=
          not_isChallengeDkParty_of_canSend hcs
        have hstEq : s₁.base.st P = s₂.base.st P := redRel_st_eq_of_not_ch hR hnotCh
        by_cases h2 : (decide (2 ≤ tStar) && (s₂.base.epoch P + 1 == tStar - 1)) = true
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
            simulateQ_pure, outer, simulateQ_liftProbTo]
          refine EvalDistEq.bind_right _ fun x => EvalDistEq.bind_right _ fun m => ?_
          have hT : ((((dhScheme D).send (s₁.base.st P).1 x).2.1, kp.1,
              (match (s₁.base.st P).2 with
                | .ek pk => mlkemEncapsTotal K pk m
                | .dk _ => (defaultMlKemCt, defaultMlKemSS)).1),
              kdf (((dhScheme D).send (s₁.base.st P).1 x).2.2)
                (match (s₁.base.st P).2 with
                  | .ek pk => mlkemEncapsTotal K pk m
                  | .dk _ => (defaultMlKemCt, defaultMlKemSS)).2) =
              ((hybridCkaScheme D K kdf).send (s₂.base.st P) (x, (seedStar, m))).2 := by
            cases hst : (s₂.base.st P).2 <;> simp [hybridCkaScheme, hstEq, hst, kp]
          rw [hT]
          refine hk _ _ _ ?_
          let out2 := (hybridCkaScheme D K kdf).send (s₂.base.st P) (x, (seedStar, m))
          have hsupp : (some out2.2,
              ({ s₂ with base := s₂.base.afterSend P out2.1 out2.2.1 } : RevealDhState Sc Pt)) ∈
              support ((eagerBothImpl D K kdf tStar (fun dh _ => pure (kdf dh ssStar))
                seedStar mStar (.inr (.inl (.inl (.inl (.inl (.inl (.inl P)))))))).run s₂) := by
            simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind, h1, h2, Bool.false_eq_true, ↓reduceIte,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc, mem_support_bind_iff,
              mem_support_pure_iff]
            exact ⟨x, by simp, m, by simp, rfl⟩
          have hinv' := hpres _ hsupp
          have ht2 : 2 ≤ tStar := by simp at h2; exact h2.1
          have heq : s₂.base.epoch P + 1 = tStar - 1 := by simp at h2; exact h2.2
          have hPR : P = (Party.senderOf tStar).other := by
            have hsends : P.sendsIn (s₂.base.epoch P + 1) = true :=
              ((by simpa [GameState.canSend] using hcs : _ ∧ _)).2
            exact eq_senderOf_other_of_sendsIn_pred ht2 (heq ▸ hsends)
          refine ⟨hinv', by simp [GameState.afterSend, hR.epochEq],
            by cases hst : (s₂.base.st P).2 <;> simp [GameState.afterSend, hybridCkaScheme, hstEq, hst, kp], hR.challCtEq, hR.bRed,
            hR.bReal, ?_, ?_, ?_⟩
          · intro Q
            by_cases hQP : Q = P
            · subst hQP; simp [GameState.afterSend, hybridCkaScheme, hstEq]
            · simp [GameState.afterSend, Function.update_of_ne hQP, hR.dhEq Q]
          · intro Q hnotQ
            by_cases hQP : Q = P
            · subst hQP
              have hch : isChallengeDkParty tStar (Function.update s₂.base.epoch Q (s₂.base.epoch Q + 1)) Q = true := by
                simp [isChallengeDkParty, ht, ← hPR, heq]
              simp only [GameState.afterSend] at hnotQ
              exact absurd hnotQ (by rw [hch]; decide)
            · simp only [GameState.afterSend, Function.update_of_ne hQP] at hnotQ ⊢
              exact hR.kemEqOfNotCh Q (by simpa [isChallengeDkParty, Function.update_of_ne hQP] using hnotQ)
          · intro Q hchQ
            by_cases hQP : Q = P
            · subst hQP; simp [GameState.afterSend]
            · simp only [GameState.afterSend, Function.update_of_ne hQP] at hchQ ⊢
              exact hR.kemDummyOfCh Q (by simpa [isChallengeDkParty, Function.update_of_ne hQP] using hchQ)
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
            simulateQ_pure, outer, simulateQ_liftProbTo, hstEq]
          refine EvalDistEq.bind_right _ fun r => hk _ _ _ ?_
          let out2 := (hybridCkaScheme D K kdf).send (s₂.base.st P) r
          have hsupp : (some out2.2,
              ({ s₂ with base := s₂.base.afterSend P out2.1 out2.2.1 } : RevealDhState Sc Pt)) ∈
              support ((eagerBothImpl D K kdf tStar (fun dh _ => pure (kdf dh ssStar))
                seedStar mStar (.inr (.inl (.inl (.inl (.inl (.inl (.inl P)))))))).run s₂) := by
            simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind, h1, h2, Bool.false_eq_true, ↓reduceIte,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc, mem_support_bind_iff,
              mem_support_pure_iff]
            exact ⟨r, by simp, rfl⟩
          have hinv' := hpres _ hsupp
          have hnePred : s₂.base.epoch P + 1 ≠ tStar - 1 := by
            intro heq
            have : 2 ≤ tStar := by omega
            simp [this, heq] at h2
          refine ⟨hinv', by simp [GameState.afterSend, hR.epochEq],
            by simp [GameState.afterSend], hR.challCtEq, hR.bRed, hR.bReal, ?_, ?_, ?_⟩
          · intro Q
            by_cases hQP : Q = P
            · subst hQP; simp [GameState.afterSend]
            · simp [GameState.afterSend, Function.update_of_ne hQP, hR.dhEq Q]
          · intro Q hnotQ
            by_cases hQP : Q = P
            · subst hQP; simp [GameState.afterSend]
            · simp only [GameState.afterSend, Function.update_of_ne hQP] at hnotQ ⊢
              exact hR.kemEqOfNotCh Q (by simpa [isChallengeDkParty, Function.update_of_ne hQP] using hnotQ)
          · intro Q hchQ
            by_cases hQP : Q = P
            · subst hQP
              simp [isChallengeDkParty, GameState.afterSend, hnePred] at hchQ
            · simp only [GameState.afterSend, Function.update_of_ne hQP] at hchQ ⊢
              exact hR.kemDummyOfCh Q (by simpa [isChallengeDkParty, Function.update_of_ne hQP] using hchQ)
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        liftCkaImpl_run, CryptoGames.CKA.sendWithAdversaryCoinsImpl, QueryImpl.add_apply_inr,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hcanSendEq,
        hR.epochEq]
      by_cases h1 : (!(s₂.base.canSend P) || !decide (s₂.base.epoch P + 1 + 2 ≤ tStar)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure]
        exact hk none s₁ s₂ hR
      · have hcs : s₂.base.canSend P = true := by cases h : s₂.base.canSend P <;> simp_all
        have hle : s₂.base.epoch P + 1 + 2 ≤ tStar := by by_contra h; simp [h] at h1
        have hstEq : s₁.base.st P = s₂.base.st P :=
          redRel_st_eq_of_not_ch hR (not_isChallengeDkParty_of_canSend hcs)
        simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, simulateQ_pure, hstEq]
        refine hk _ _ _ ?_
        let out2 := (hybridCkaScheme D K kdf).send (s₂.base.st P) r
        have hsupp : (some out2.2,
            ({ s₂ with base := s₂.base.afterSend P out2.1 out2.2.1 } : RevealDhState Sc Pt)) ∈
            support ((eagerBothImpl D K kdf tStar (fun dh _ => pure (kdf dh ssStar))
              seedStar mStar (.inr (.inl (.inl (.inl (.inl (.inl (.inr (P, r))))))))).run s₂) := by
          simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
            CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get, pure_bind,
            h1, Bool.false_eq_true, ↓reduceIte, StateT.run_set, StateT.run_pure,
            mem_support_pure_iff, out2]
        have hinv' := hpres _ hsupp
        refine ⟨hinv', by simp [GameState.afterSend, hR.epochEq],
          by simp [GameState.afterSend], hR.challCtEq, hR.bRed, hR.bReal, ?_, ?_, ?_⟩
        · intro Q
          by_cases hQP : Q = P
          · subst hQP; simp [GameState.afterSend]
          · simp [GameState.afterSend, Function.update_of_ne hQP, hR.dhEq Q]
        · intro Q hnotQ
          by_cases hQP : Q = P
          · subst hQP; simp [GameState.afterSend]
          · simp only [GameState.afterSend, Function.update_of_ne hQP] at hnotQ ⊢
            exact hR.kemEqOfNotCh Q (by simpa [isChallengeDkParty, Function.update_of_ne hQP] using hnotQ)
        · intro Q hchQ
          by_cases hQP : Q = P
          · subst hQP
            simp only [isChallengeDkParty, GameState.afterSend, Function.update_self,
              Bool.and_eq_true, beq_iff_eq] at hchQ
            omega
          · simp only [GameState.afterSend, Function.update_of_ne hQP] at hchQ ⊢
            exact hR.kemDummyOfCh Q (by simpa [isChallengeDkParty, Function.update_of_ne hQP] using hchQ)
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
        pure_bind, hcanSendEq, hR.epochEq]
      by_cases h1 : (!(s₂.base.canSend P) || s₂.base.epoch P + 1 != tStar) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
        exact hk none s₁ s₂ hR
      · have hcs : s₂.base.canSend P = true := by cases h : s₂.base.canSend P <;> simp_all
        have heq : s₂.base.epoch P + 1 = tStar := by
          have hne : (s₂.base.epoch P + 1 != tStar) = false := by
            cases h : (s₂.base.epoch P + 1 != tStar) <;> simp_all
          simpa [bne_iff_ne] using hne
        have hPS : P = Party.senderOf tStar := by
          have hsends : P.sendsIn (s₂.base.epoch P + 1) = true :=
            ((by simpa [GameState.canSend] using hcs : _ ∧ _)).2
          rw [heq] at hsends
          exact (party_sendsIn_iff_eq_senderOf P tStar).mp hsends
        have hpk : (s₂.base.st P).2 = .ek kp.1 := hPS ▸ hR.inv.pkAtSender (by rw [← hPS]; omega)
        simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
          outer, simulateQ_liftProbTo, hpk, kp, henc, Option.getD_some, hR.dhEq P]
        refine EvalDistEq.bind_right _ fun x => EvalDistEq.bind_right _ fun seedNext => ?_
        refine hk _ _ _ ?_
        have hsupp : (some ((((dhScheme D).send (s₂.base.st P).1 x).2.1,
              (mlkemKeyGen K seedNext).1, ctStar),
              kdf ((dhScheme D).send (s₂.base.st P).1 x).2.2 ssStar),
            { base := s₂.base.afterSend P
                (((dhScheme D).send (s₂.base.st P).1 x).1, .dk (mlkemKeyGen K seedNext).2)
                (((dhScheme D).send (s₂.base.st P).1 x).2.1, (mlkemKeyGen K seedNext).1, ctStar),
              challCt := some ctStar }) ∈
            support ((eagerBothImpl D K kdf tStar (fun dh _ => pure (kdf dh ssStar))
              seedStar mStar (.inr (.inl (.inl (.inl (.inl (.inr P))))))).run s₂) := by
          simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true, ↓reduceIte,
            liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc, hpk, kp, henc,
            Option.getD_some, mem_support_bind_iff, mem_support_pure_iff]
          exact ⟨x, by simp, seedNext, by simp, rfl⟩
        have hinv' := hpres _ hsupp
        refine ⟨hinv', by simp [GameState.afterSend, hR.epochEq],
          by simp [GameState.afterSend], rfl, hR.bRed, hR.bReal, ?_, ?_, ?_⟩
        · intro Q
          by_cases hQP : Q = P
          · subst hQP; simp [GameState.afterSend]
          · simp [GameState.afterSend, Function.update_of_ne hQP, hR.dhEq Q]
        · intro Q hnotQ
          by_cases hQP : Q = P
          · subst hQP; simp [GameState.afterSend]
          · simp only [GameState.afterSend, Function.update_of_ne hQP] at hnotQ ⊢
            exact hR.kemEqOfNotCh Q (by simpa [isChallengeDkParty, Function.update_of_ne hQP] using hnotQ)
        · intro Q hchQ
          by_cases hQP : Q = P
          · subst hQP
            simp only [isChallengeDkParty, GameState.afterSend, Function.update_self,
              Bool.and_eq_true, beq_iff_eq] at hchQ
            exact absurd hchQ.1.2 (hPS ▸ hS_ne_R)
          · simp only [GameState.afterSend, Function.update_of_ne hQP] at hchQ ⊢
            exact hR.kemDummyOfCh Q (by simpa [isChallengeDkParty, Function.update_of_ne hQP] using hchQ)
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        liftCkaImpl_run, CryptoGames.CKA.receiveImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind, hcanRecvEq, hR.lastMsgEq]
      cases hcr : s₂.base.canReceive P
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind,
          simulateQ_pure]
        exact hk none s₁ s₂ hR
      · cases hm : s₂.base.lastMsg
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            pure_bind, simulateQ_pure]
          exact hk none s₁ s₂ hR
        · rename_i T
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure]
          refine hk (some ()) _ _ ?_
          let rcv2 := ((hybridCkaScheme D K kdf).receive (s₂.base.st P) T).1
          have hsupp : (some (),
              ({ s₂ with base := s₂.base.afterReceive P rcv2 } : RevealDhState Sc Pt)) ∈
              support ((eagerBothImpl D K kdf tStar (fun dh _ => pure (kdf dh ssStar))
                seedStar mStar (.inr (.inl (.inl (.inl (.inr P)))))).run s₂) := by
            simp [eagerBothImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl, hcr, hm, rcv2]
          have hinv' := hpres _ hsupp
          have hnotCh' := not_isChallengeDkParty_afterReceive hR.inv.pp (tStar := tStar) hcr
          refine ⟨hinv', by simp [GameState.afterReceive, hR.epochEq],
            by simp [GameState.afterReceive, hR.lastMsgEq], hR.challCtEq, hR.bRed, hR.bReal,
            ?_, ?_, ?_⟩
          · intro Q
            by_cases hQP : Q = P
            · subst hQP; simp [GameState.afterReceive, hybridCkaScheme, hR.dhEq Q]
            · simp [GameState.afterReceive, Function.update_of_ne hQP, hR.dhEq Q]
          · intro Q hnotQ
            by_cases hQP : Q = P
            · subst hQP; simp [GameState.afterReceive, hybridCkaScheme]
            · simp only [GameState.afterReceive, Function.update_of_ne hQP] at hnotQ ⊢
              exact hR.kemEqOfNotCh Q (by simpa [isChallengeDkParty, Function.update_of_ne hQP] using hnotQ)
          · intro Q hchQ
            by_cases hQP : Q = P
            · subst hQP
              simp only [GameState.afterReceive] at hchQ
              exact absurd hchQ (by rw [hnotCh']; decide)
            · simp only [GameState.afterReceive, Function.update_of_ne hQP] at hchQ ⊢
              exact hR.kemDummyOfCh Q (by simpa [isChallengeDkParty, Function.update_of_ne hQP] using hchQ)
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        liftCkaImpl_run, CryptoGames.CKA.corrImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind, hallowEq, hfinEq]
      by_cases h1 : (s₂.base.allowCorr tStar || s₂.base.finished 1 tStar P) = true
      · have hstEq : s₁.base.st P = s₂.base.st P :=
          redRel_st_eq_of_not_ch hR (not_isChallengeDkParty_of_corr h1)
        simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
          hstEq]
        exact hk (some (s₂.base.st P)) s₁ s₂ hR
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
          simulateQ_pure]
        exact hk none s₁ s₂ hR
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        revealDhExposureImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
        StateT.run_get, StateT.run_pure, pure_bind, simulateQ_pure, hR.dhEq P]
      exact hk (s₂.base.st P).1 s₁ s₂ hR
    · simp only [QueryImpl.mapStateTBase, StateT.run_mk, redMlKemCcaImpl, eagerBothImpl,
        revealDhProbeImpl, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind,
        hR.epochEq, hR.challCtEq]
      by_cases hch : isChallengeDkParty tStar s₂.base.epoch P = true
      · have hP_eq : P = (Party.senderOf tStar).other := by
          simp [isChallengeDkParty] at hch; exact hch.1.2
        have hep_eq : s₂.base.epoch P = tStar - 1 := by
          simp [isChallengeDkParty] at hch; exact hch.2
        have hdk2 : (s₂.base.st P).2 = .dk kp.2 := by
          rw [hP_eq] at hep_eq ⊢; exact hR.inv.dkAtRecv hep_eq
        have hdk1 : (s₁.base.st P).2 = .dk defaultMlKemDk := hR.kemDummyOfCh P hch
        simp only [hdk1, hdk2, hch, ↓reduceIte]
        cases hct : s₂.challCt with
        | none =>
          simp only [StateT.run_pure, simulateQ_pure, pure_bind]
          exact hk none s₁ s₂ hR
        | some ct =>
          have hctEq : ct = ctStar := by
            have := hR.inv.ctMatch ct hct
            simpa using this
          rw [hctEq]
          by_cases heq : (T.2.2 == ctStar) = true
          · simp only [heq, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
            exact hk none s₁ s₂ hR
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_pure, pure_bind, bind_assoc, mlkemDecapsQuery, simulateQ_bind,
              simulateQ_pure, simulateQ_query_apply, outer, QueryImpl.add_apply_inr, decImpl,
              hybridCkaScheme, hR.dhEq P, hdk2]
            exact hk _ s₁ s₂ hR
      · have hnot : isChallengeDkParty tStar s₂.base.epoch P = false := by
          cases h : isChallengeDkParty tStar s₂.base.epoch P <;> simp_all
        have hstEq : s₁.base.st P = s₂.base.st P := redRel_st_eq_of_not_ch hR hnot
        simp only [hstEq, hnot, Bool.false_eq_true, ↓reduceIte]
        cases (s₂.base.st P).2 <;>
          simp only [StateT.run_pure, simulateQ_pure, pure_bind] <;> exact hk _ s₁ s₂ hR
  by_cases h1 : tStar == 1
  · simp only [h1, ↓reduceIte, pure_bind]
    have hc := hcouple defaultMlKemSeed
    simp only [h1, ↓reduceIte] at hc
    exact hc
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_liftProbTo,
      pure_bind]
    refine EvalDistEq.bind_right _ fun s₀ => ?_
    have hc := hcouple s₀
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc
    exact hc

/-- Eager-`ssStar` vs lazy-`ss'` equivalence for `challKeyRandAlways` (at fixed `seedStar, mStar`):
pre-sampling `ssStar ← $ᵗ MlKemSS` matches sampling `ss'` lazily inside `chall-P`. -/
private theorem eagerSs_eq_eagerRandAlways (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar) (A : RevealDhAdversary Sc Pt CKey)
    (seedStar : MlKemSeed) (mStar : MlKemRand) :
    (do
        let ssStar ← ($ᵗ MlKemSS : ProbComp MlKemSS)
        eagerInner D K kdf tStar (fun dh _ => pure (kdf dh ssStar)) A seedStar mStar) =ᵈ
      eagerInner D K kdf tStar (challKeyRandAlways kdf) A seedStar mStar := by
  unfold eagerInner
  have hswap : ∀ (k : HybridKey Sc),
      (do
          let ssStar ← ($ᵗ MlKemSS : ProbComp MlKemSS)
          (simulateQ (eagerBothImpl D K kdf tStar (fun dh _ => pure (kdf dh ssStar))
            seedStar mStar) A).run'
            { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }) =ᵈ
        (simulateQ (eagerBothImpl D K kdf tStar (challKeyRandAlways kdf) seedStar mStar) A).run'
          { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false } := by
    intro k
    refine eager_eq_lazy_single_use
      (eagerBothImpl D K kdf tStar (challKeyRandAlways kdf) seedStar mStar)
      (fun ssStar => eagerBothImpl D K kdf tStar (fun dh _ => pure (kdf dh ssStar)) seedStar mStar)
      (usedEpochGe tStar)
      (fun ssStar t s hu => ?_)
      (fun t s hu => ?_)
      A _ (by unfold usedEpochGe CryptoGames.CKA.initState; simp; omega)
    · have hge : tStar ≤ max (s.base.epoch .A) (s.base.epoch .B) := by
        simpa [usedEpochGe] using hu
      rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
      · refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inl] at hz
        rw [mem_support_liftTarget_ofLift_run hz]; exact hu
      · refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · by_cases h2 : (decide (2 ≤ tStar) && (s.base.epoch P + 1 == tStar - 1)) = true <;>
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
              mem_support_pure_iff] at hz
          · rcases hz with ⟨_, _, _, _, rfl⟩
            simpa [usedEpochGe, GameState.afterSend] using
              max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
          · rcases hz with ⟨_, _, rfl⟩
            simpa [usedEpochGe, GameState.afterSend] using
              max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
      · refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get,
          pure_bind] at hz
        by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          rcases hz with rfl
          simpa [usedEpochGe, GameState.afterSend] using
            max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
      · have href : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true := by
          cases hcs : s.base.canSend P
          · simp
          · have hm := epoch_eq_max_of_canSend hcs
            simp only [Bool.not_true, Bool.false_or, bne_iff_ne]; omega
        refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, href, ↓reduceIte], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, href, ↓reduceIte, StateT.run_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        cases hcr : s.base.canReceive P <;> simp only [hcr, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hu
        · cases hm : s.base.lastMsg <;> simp only [hm, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          · rcases hz with rfl; exact hu
          · rcases hz with rfl
            simpa [usedEpochGe, GameState.afterReceive] using
              max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
      · refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
          rcases hz with rfl <;> exact hu
      · refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, revealDhProbeImpl, StateT.run_bind,
          StateT.run_get, pure_bind] at hz
        cases hst : (s.base.st P).2 <;> simp only [hst, StateT.run_pure, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hu
        · by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
          · simp only [hch, ↓reduceIte] at hz
            cases hct : s.challCt <;> simp only [hct, StateT.run_pure, mem_support_pure_iff] at hz
            · rcases hz with rfl; exact hu
            · rename_i ct
              by_cases heq : (T.2.2 == ct) = true <;>
                simp only [heq, ↓reduceIte, Bool.false_eq_true, StateT.run_pure,
                  mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact hu
          · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact hu
    · have hlt : max (s.base.epoch .A) (s.base.epoch .B) < tStar := by
        have : ¬(tStar ≤ max (s.base.epoch .A) (s.base.epoch .B)) := by
          simpa [usedEpochGe] using hu
        omega
      rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
      · left; intro _; refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inl] at hz
        rw [mem_support_liftTarget_ofLift_run hz]; exact hu
      · left; intro _; refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
          have hne : s.base.epoch P + 1 ≠ tStar := by intro heq; simp [heq] at h1
          have hm := epoch_eq_max_of_canSend hcs
          have hlt' := max_update_eq_of_le (P := P) (n := s.base.epoch P + 1) hlt (by omega)
          by_cases h2 : (decide (2 ≤ tStar) && (s.base.epoch P + 1 == tStar - 1)) = true <;>
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
              mem_support_pure_iff] at hz
          · rcases hz with ⟨_, _, _, _, rfl⟩
            simp [usedEpochGe, GameState.afterSend, Nat.not_le.mpr hlt']
          · rcases hz with ⟨_, _, rfl⟩
            simp [usedEpochGe, GameState.afterSend, Nat.not_le.mpr hlt']
      · left; intro _; refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get,
          pure_bind] at hz
        by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          rcases hz with rfl
          have hle : s.base.epoch P + 1 + 2 ≤ tStar := by by_contra h; simp [h] at h1
          have hlt' := max_update_eq_of_le (P := P) (n := s.base.epoch P + 1) hlt (by omega)
          simp [usedEpochGe, GameState.afterSend, Nat.not_le.mpr hlt']
      · by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
        · left; intro ssStar
          refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte], fun z hz => ?_⟩
          simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · right
          have heq : s.base.epoch P + 1 = tStar := by
            have hne : (s.base.epoch P + 1 != tStar) = false := by
              cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
            simpa [bne_iff_ne] using hne
          refine ⟨?_, fun ssStar z hz => ?_⟩
          · simp only [eagerBothImpl, challKeyRandAlways, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, h1,
              Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
              bind_assoc]
            refine (evalDistEq_bind_swap ($ᵗ MlKemSS : ProbComp MlKemSS)
                ($ᵗ Sc : ProbComp Sc) _).trans ?_
            refine EvalDistEq.bind_right _ fun x => ?_
            exact evalDistEq_bind_swap ($ᵗ MlKemSS : ProbComp MlKemSS)
                ($ᵗ MlKemSeed : ProbComp MlKemSeed) _
          · simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true, ↓reduceIte,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc, mem_support_bind_iff,
              mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, _, _, rfl⟩
            unfold usedEpochGe GameState.afterSend
            dsimp only
            have hge := max_update_self_ge (epoch := s.base.epoch) (P := P)
              (n := s.base.epoch P + 1)
            simp; omega
      · left; intro _; refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        cases hcr : s.base.canReceive P <;> simp only [hcr, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hu
        · cases hm : s.base.lastMsg <;> simp only [hm, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          · rcases hz with rfl; exact hu
          · rcases hz with rfl
            have hcrEq : s.base.epoch P.other = s.base.epoch P + 1 := by
              simpa [GameState.canReceive] using hcr
            have hleOther := epoch_other_le_max (epoch := s.base.epoch) P
            have hlt' := max_update_eq_of_le (P := P) (n := s.base.epoch P + 1) hlt (by omega)
            simp [usedEpochGe, GameState.afterReceive, Nat.not_le.mpr hlt']
      · left; intro _; refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
          rcases hz with rfl <;> exact hu
      · left; intro _; refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · left; intro _; refine ⟨by simp only [eagerBothImpl, QueryImpl.add_apply_inr], fun z hz => ?_⟩
        simp only [eagerBothImpl, QueryImpl.add_apply_inr, revealDhProbeImpl, StateT.run_bind,
          StateT.run_get, pure_bind] at hz
        cases hst : (s.base.st P).2 <;> simp only [hst, StateT.run_pure, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hu
        · by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
          · simp only [hch, ↓reduceIte] at hz
            cases hct : s.challCt <;> simp only [hct, StateT.run_pure, mem_support_pure_iff] at hz
            · rcases hz with rfl; exact hu
            · rename_i ct
              by_cases heq : (T.2.2 == ct) = true <;>
                simp only [heq, ↓reduceIte, Bool.false_eq_true, StateT.run_pure,
                  mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact hu
          · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact hu
  refine (evalDistEq_bind_swap ($ᵗ MlKemSS : ProbComp MlKemSS)
      ($ᵗ Sc : ProbComp Sc) _).trans ?_
  refine EvalDistEq.bind_right _ fun x₀ => ?_
  by_cases h1 : tStar == 1
  · simp only [h1, ↓reduceIte, pure_bind]
    exact hswap (x₀, seedStar)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine (evalDistEq_bind_swap ($ᵗ MlKemSS : ProbComp MlKemSS)
        ($ᵗ MlKemSeed : ProbComp MlKemSeed) _).trans ?_
    exact EvalDistEq.bind_right _ fun s₀ => hswap (x₀, s₀)

/-- Generic agreement lemma for `eagerInner`: if two challenge-key functions agree on
`mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar`, then their `eagerInner` executions are
distributionally identical (`=ᵈ`). -/
private theorem eagerInner_congr_challKey (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar)
    (ck₁ ck₂ : Pt → Option (MlKemCt × MlKemSS) → ProbComp CKey)
    (A : RevealDhAdversary Sc Pt CKey) (seedStar : MlKemSeed) (mStar : MlKemRand)
    (hck : ∀ dh, ck₁ dh (mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar) =ᵈ
      ck₂ dh (mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar)) :
    eagerInner D K kdf tStar ck₁ A seedStar mStar =ᵈ
      eagerInner D K kdf tStar ck₂ A seedStar mStar := by
  let kp := mlkemKeyGen K seedStar
  let ctOpt := Prod.fst <$> mlkemEncaps K kp.1 mStar
  unfold eagerInner
  refine EvalDistEq.bind_right _ fun x₀ => ?_
  have hrun : ∀ s₀ : MlKemSeed,
      let initK := if tStar == 1 then (x₀, seedStar) else (x₀, s₀)
      (simulateQ (eagerBothImpl D K kdf tStar ck₁ seedStar mStar) A).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false } =ᵈ
      (simulateQ (eagerBothImpl D K kdf tStar ck₂ seedStar mStar) A).run'
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false } := by
    intro s₀ initK
    have hinit : KemTrackInv tStar kp.1 kp.2 ctOpt
        { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) initK false } := by
      have h := kemTrackInv_init D K kdf tStar ht seedStar ctOpt x₀ s₀
      by_cases h1 : tStar = 1 <;> simpa [initK, kp, h1] using h
    refine evalDistEq_simulateQ_run'_of_map _ _ (KemTrackInv tStar kp.1 kp.2 ctOpt) id
      (kemTrackInv_preserved D K kdf tStar ht ck₁ seedStar mStar)
      (fun t s hI => ?_) A hinit
    rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
    · simp [eagerBothImpl]
    · simp [eagerBothImpl]
    · simp [eagerBothImpl]
    · simp only [id_eq, eagerBothImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind]
      by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
      · simp [h1]
      · have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
        have heq : s.base.epoch P + 1 = tStar := by
          have hne : (s.base.epoch P + 1 != tStar) = false := by
            cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
          simpa [bne_iff_ne] using hne
        have hPS : P = Party.senderOf tStar := by
          have hsends : P.sendsIn (s.base.epoch P + 1) = true :=
            ((by simpa [GameState.canSend] using hcs : _ ∧ _)).2
          rw [heq] at hsends
          exact (party_sendsIn_iff_eq_senderOf P tStar).mp hsends
        have hpk : (s.base.st P).2 = .ek kp.1 := hPS ▸ hI.pkAtSender (by rw [← hPS]; omega)
        simp only [h1, Bool.false_eq_true, ↓reduceIte, hpk, StateT.run_bind, liftM_stateT_run,
          StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_bind, map_pure]
        refine EvalDistEq.bind_right _ fun x => EvalDistEq.bind_right _ fun seedNext => ?_
        exact (hck _).bind_left _
    · simp [eagerBothImpl]
    · simp [eagerBothImpl]
    · simp [eagerBothImpl]
    · simp [eagerBothImpl]
  by_cases h1 : tStar == 1
  · simp only [h1, ↓reduceIte, pure_bind]
    simpa [h1] using hrun defaultMlKemSeed
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine EvalDistEq.bind_right _ fun s₀ => ?_
    simpa [h1] using hrun s₀

/-- **Hop 1 (`G_1` vs `G_0`):** exact equality with `mlkemIndCcaAdvantage K (redMlKemCca ...)`. -/
private theorem hop1_mlkemIndCca (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (A : RevealDhAdversary Sc Pt CKey) :
    𝒟[eagerCustomBranch D K kdf tStar (challKeyRandOnSome kdf) A].boolDist
      𝒟[eagerCustomBranch D K kdf tStar (challKeyReal kdf) A] =
      mlkemIndCcaAdvantage K (redMlKemCca D K kdf tStar A) := by
  rw [mlkemIndCcaAdvantage_eq_boolDist]
  let p : ProbComp (MlKemSeed × MlKemRand) := $ᵗ (MlKemSeed × MlKemRand)
  let bad : MlKemSeed × MlKemRand → Bool := fun z =>
    (mlkemEncaps K (mlkemKeyGen K z.1).1 z.2).isNone
  let f₁ : MlKemSeed × MlKemRand → ProbComp Bool := fun z =>
    eagerInner D K kdf tStar (challKeyRandOnSome kdf) A z.1 z.2
  let f₂ : MlKemSeed × MlKemRand → ProbComp Bool := fun z =>
    eagerInner D K kdf tStar (challKeyReal kdf) A z.1 z.2
  let g₁ : MlKemSeed × MlKemRand → ProbComp Bool := fun z =>
    let kp := mlkemKeyGen K z.1
    match mlkemEncaps K kp.1 z.2 with
    | none => ($ᵗ Bool : ProbComp Bool)
    | some (ctStar, _) => do
      let ssStar ← ($ᵗ MlKemSS : ProbComp MlKemSS)
      let decImpl : QueryImpl mlkemDecapsSpec ProbComp := fun ct =>
        if ct == ctStar then pure none else pure (some (mlkemDecaps K kp.2 ct))
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + decImpl)
        (redMlKemCca D K kdf tStar A kp.1 ctStar ssStar)
  let g₂ : MlKemSeed × MlKemRand → ProbComp Bool := fun z =>
    let kp := mlkemKeyGen K z.1
    match mlkemEncaps K kp.1 z.2 with
    | none => ($ᵗ Bool : ProbComp Bool)
    | some (ctStar, ssReal) =>
      let decImpl : QueryImpl mlkemDecapsSpec ProbComp := fun ct =>
        if ct == ctStar then pure none else pure (some (mlkemDecaps K kp.2 ct))
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + decImpl)
        (redMlKemCca D K kdf tStar A kp.1 ctStar ssReal)
  have hf1 : eagerCustomBranch D K kdf tStar (challKeyRandOnSome kdf) A =ᵈ p >>= f₁ := by
    refine EvalDistEq.trans ?_
      ((evalDistEq_uniformSample_prod (α := MlKemSeed) (β := MlKemRand)).bind_left f₁).symm
    simp only [eagerCustomBranch, f₁, bind_assoc, pure_bind]
    exact EvalDistEq.rfl
  have hf2 : eagerCustomBranch D K kdf tStar (challKeyReal kdf) A =ᵈ p >>= f₂ := by
    refine EvalDistEq.trans ?_
      ((evalDistEq_uniformSample_prod (α := MlKemSeed) (β := MlKemRand)).bind_left f₂).symm
    simp only [eagerCustomBranch, f₂, bind_assoc, pure_bind]
    exact EvalDistEq.rfl
  have hg1 : mlkemIndCcaBranch K true (redMlKemCca D K kdf tStar A) =ᵈ p >>= g₁ := by
    refine EvalDistEq.trans ?_
      ((evalDistEq_uniformSample_prod (α := MlKemSeed) (β := MlKemRand)).bind_left g₁).symm
    unfold mlkemIndCcaBranch g₁
    simp only [bind_assoc, pure_bind, ↓reduceIte]
    exact EvalDistEq.rfl
  have hg2 : mlkemIndCcaBranch K false (redMlKemCca D K kdf tStar A) =ᵈ p >>= g₂ := by
    refine EvalDistEq.trans ?_
      ((evalDistEq_uniformSample_prod (α := MlKemSeed) (β := MlKemRand)).bind_left g₂).symm
    unfold mlkemIndCcaBranch g₂
    simp only [bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
    exact EvalDistEq.rfl
  rw [hf1.evalDist_eq, hf2.evalDist_eq, hg1.evalDist_eq, hg2.evalDist_eq]
  refine boolDist_bind_eq_of_bad_eq p bad f₁ f₂ g₁ g₂ ?_ ?_
  · intro ⟨seedStar, mStar⟩ hbad
    have hnone : mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar = none := by
      simpa [bad, Option.isNone_iff_eq_none] using hbad
    refine ⟨?_, by simp [g₁, g₂, hnone]⟩
    dsimp only [f₁, f₂]
    exact (eagerInner_congr_challKey D K kdf tStar ht _ _ A seedStar mStar fun dh => by
      simp [challKeyRandOnSome, challKeyReal, hnone]).evalDist_eq
  · intro ⟨seedStar, mStar⟩ hgood
    cases henc : mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar with
    | none => simp [bad, henc] at hgood
    | some pair =>
      rcases pair with ⟨ctStar, ssReal⟩
      constructor
      · dsimp only [f₁, g₁]
        rw [henc]
        have h1 : eagerInner D K kdf tStar (challKeyRandOnSome kdf) A seedStar mStar =ᵈ
            eagerInner D K kdf tStar (challKeyRandAlways kdf) A seedStar mStar :=
          eagerInner_congr_challKey D K kdf tStar ht _ _ A seedStar mStar fun dh => by
            simp [challKeyRandOnSome, challKeyRandAlways, henc]
        have h2 := (eagerSs_eq_eagerRandAlways D K kdf tStar ht A seedStar mStar).symm
        have h3 : (do
              let ssStar ← ($ᵗ MlKemSS : ProbComp MlKemSS)
              eagerInner D K kdf tStar (fun dh _ => pure (kdf dh ssStar)) A seedStar mStar) =ᵈ
            (do
              let ssStar ← ($ᵗ MlKemSS : ProbComp MlKemSS)
              let kp := mlkemKeyGen K seedStar
              let decImpl : QueryImpl mlkemDecapsSpec ProbComp := fun ct =>
                if ct == ctStar then pure none else pure (some (mlkemDecaps K kp.2 ct))
              simulateQ (QueryImpl.ofLift unifSpec ProbComp + decImpl)
                (redMlKemCca D K kdf tStar A kp.1 ctStar ssStar)) :=
          EvalDistEq.bind_right _ fun ssStar =>
            (sim_redMlKemCca_eq_eagerInner D K kdf tStar ht A seedStar mStar ctStar ssReal ssStar
              henc).symm
        exact (h1.trans (h2.trans h3)).evalDist_eq
      · dsimp only [f₂, g₂]
        rw [henc]
        have h1 : eagerInner D K kdf tStar (challKeyReal kdf) A seedStar mStar =ᵈ
            eagerInner D K kdf tStar (fun dh _ => pure (kdf dh ssReal)) A seedStar mStar :=
          eagerInner_congr_challKey D K kdf tStar ht _ _ A seedStar mStar fun dh => by
            simp [challKeyReal, henc]
        have h2 := (sim_redMlKemCca_eq_eagerInner D K kdf tStar ht A seedStar mStar ctStar ssReal
          ssReal henc).symm
        exact (h1.trans h2).evalDist_eq

/-! ## 5. Hop 2 (Encapsulation-Failure `δ_mlkem` Gap) & Hop 3 (`SpqrKdfPrf`) -/

/-- **Hop 2 (`G_1'` vs `G_1`):** bounded by `δ_mlkem` under `K.CorrectWith δ_mlkem`. -/
private theorem hop2_encapsFailure (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (tStar : ℕ) (ht : 1 ≤ tStar) (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem)
    (A : RevealDhAdversary Sc Pt CKey) :
    𝒟[eagerCustomBranch D K kdf tStar (challKeyRandAlways kdf) A].boolDist
      𝒟[eagerCustomBranch D K kdf tStar (challKeyRandOnSome kdf) A] ≤ δ_mlkem := by
  let p : ProbComp (MlKemSeed × MlKemRand) := $ᵗ (MlKemSeed × MlKemRand)
  let bad : MlKemSeed × MlKemRand → Bool := fun z =>
    (mlkemEncaps K (mlkemKeyGen K z.1).1 z.2).isNone
  let f₁ : MlKemSeed × MlKemRand → ProbComp Bool := fun z =>
    eagerInner D K kdf tStar (challKeyRandAlways kdf) A z.1 z.2
  let f₂ : MlKemSeed × MlKemRand → ProbComp Bool := fun z =>
    eagerInner D K kdf tStar (challKeyRandOnSome kdf) A z.1 z.2
  have hf1 : eagerCustomBranch D K kdf tStar (challKeyRandAlways kdf) A =ᵈ p >>= f₁ := by
    refine EvalDistEq.trans ?_
      ((evalDistEq_uniformSample_prod (α := MlKemSeed) (β := MlKemRand)).bind_left f₁).symm
    simp only [eagerCustomBranch, f₁, bind_assoc, pure_bind]
    exact EvalDistEq.rfl
  have hf2 : eagerCustomBranch D K kdf tStar (challKeyRandOnSome kdf) A =ᵈ p >>= f₂ := by
    refine EvalDistEq.trans ?_
      ((evalDistEq_uniformSample_prod (α := MlKemSeed) (β := MlKemRand)).bind_left f₂).symm
    simp only [eagerCustomBranch, f₂, bind_assoc, pure_bind]
    exact EvalDistEq.rfl
  rw [hf1.evalDist_eq, hf2.evalDist_eq]
  refine le_trans (boolDist_bind_le_of_good p bad f₁ f₂ ?_) ?_
  · intro ⟨seedStar, mStar⟩ hgood
    cases henc : mlkemEncaps K (mlkemKeyGen K seedStar).1 mStar with
    | none => simp [bad, henc] at hgood
    | some _ =>
      exact (eagerInner_congr_challKey D K kdf tStar ht _ _ A seedStar mStar fun dh => by
        simp [challKeyRandAlways, challKeyRandOnSome, henc]).evalDist_eq
  · have hrew : (p >>= fun z => pure (bad z)) =ᵈ
        (do let seed ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
            let m ← ($ᵗ MlKemRand : ProbComp MlKemRand)
            pure (mlkemEncaps K (mlkemKeyGen K seed).1 m).isNone) := by
      refine ((evalDistEq_uniformSample_prod (α := MlKemSeed) (β := MlKemRand)).bind_left
        (fun z => pure (bad z))).trans ?_
      simp only [bad, bind_assoc, pure_bind]
      exact EvalDistEq.rfl
    rw [← bind_pure_comp, hrew.evalDist_eq]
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
  refine bind_congr fun b => ?_
  cases b <;> simp

/-- **Hop 3 (`G_2` vs `G_1'_lazy`):** exact equality with `(spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf ...)`. -/
private theorem hop3_spqrKdfPrf [DecidableEq Pt] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) (ht : 1 ≤ tStar)
    (A : RevealDhAdversary Sc Pt CKey) :
    𝒟[lazyCustomBranch D K kdf tStar challKeyUnif A].boolDist
      𝒟[lazyCustomBranch D K kdf tStar (challKeyRandAlways kdf) A] =
      (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf tStar A) := by
  rw [prfAdvantage_eq_boolDist]
  have hne0 : (tStar == 0) = false := by simp; omega
  let prfOuter : QueryImpl (unifSpec + MACScheme.prfSpec Pt CKey)
      (StateT (MACScheme.PRFState MlKemSS Pt CKey) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (MACScheme.PRFState MlKemSS Pt CKey) ProbComp)
      + MACScheme.prfEval (spqrKdfPrf kdf)
  have hTrue : (spqrKdfPrf kdf).branch true (redSpqrKdfPrf D K kdf tStar A) =ᵈ
      lazyCustomBranch D K kdf tStar challKeyUnif A := by
    unfold MACScheme.branch redSpqrKdfPrf lazyCustomBranch
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind]
    have hconst : (do
        let key ← ($ᵗ MlKemSS : ProbComp MlKemSS)
        let r ← (simulateQ prfOuter
          (liftProbTo (S := MACScheme.prfSpec Pt CKey)
            ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)))).run { key, b := true }
        Prod.fst <$> (simulateQ prfOuter
          ((simulateQ (redSpqrKdfPrfImpl D K kdf tStar) A).run'
            { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) r.1 false })).run r.2) =ᵈ
        (do
          let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
          (simulateQ (lazyCustomImpl D K kdf tStar challKeyUnif) A).run'
            { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }) := by
      have hbody : ∀ key : MlKemSS,
          (do
            let r ← (simulateQ prfOuter
              (liftProbTo (S := MACScheme.prfSpec Pt CKey)
                ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)))).run { key, b := true }
            Prod.fst <$> (simulateQ prfOuter
              ((simulateQ (redSpqrKdfPrfImpl D K kdf tStar) A).run'
                { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) r.1 false })).run r.2) =ᵈ
          (do
            let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
            (simulateQ (lazyCustomImpl D K kdf tStar challKeyUnif) A).run'
              { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }) := by
        intro key
        rw [simulateQ_stateT_liftProbTo]
        simp only [bind_map_left]
        refine EvalDistEq.bind_right _ fun k => ?_
        have hflat : Prod.fst <$> (simulateQ prfOuter
            ((simulateQ (redSpqrKdfPrfImpl D K kdf tStar) A).run'
              { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false })).run
              { key, b := true } =
            (simulateQ (prfOuter.mapStateTBase (redSpqrKdfPrfImpl D K kdf tStar)).flattenStateT A).run'
              ({ base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false },
               { key, b := true }) := by
          rw [QueryImpl.simulateQ_mapStateTBase_run']
          exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
        rw [hflat]
        let Inv : RevealDhState Sc Pt × MACScheme.PRFState MlKemSS Pt CKey → Prop :=
          fun p => p.2.b = true ∧ (usedEpochGe tStar p.1 = false → p.2.table = [])
        refine evalDistEq_simulateQ_run'_of_map _ _ Inv Prod.fst
          (fun t ⟨s, q⟩ hI => ?_)
          (fun t ⟨s, q⟩ hI => ?_)
          A ⟨rfl, fun _ => rfl⟩
        · rcases hI with ⟨hb, htab⟩
          dsimp only at hb htab
          rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
          · intro z hz
            simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              QueryImpl.add_apply_inl, liftM_stateT_run, simulateQ_bind, simulateQ_pure,
              simulateQ_query_apply, prfOuter, StateT.run_bind, map_bind, mem_support_bind_iff] at hz
            rcases hz with ⟨w, hw, rfl⟩
            have hw2 := mem_support_liftTarget_ofLift_run hw
            exact ⟨hw2 ▸ hb, fun hu => hw2 ▸ htab hu⟩
          · intro z hz
            simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
              pure_bind] at hz
            by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
            · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
                mem_support_pure_iff] at hz
              rcases hz with rfl; exact ⟨hb, htab⟩
            · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
                StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, StateT.run_bind, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, map_bind, map_pure,
                mem_support_bind_iff, mem_support_pure_iff] at hz
              rcases hz with ⟨r, _, rfl⟩
              refine ⟨hb, fun hu' => htab ?_⟩
              have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
              have hne : s.base.epoch P + 1 ≠ tStar := by intro heq; simp [heq] at h1
              have hlt' : max (Function.update s.base.epoch P (s.base.epoch P + 1) .A)
                  (Function.update s.base.epoch P (s.base.epoch P + 1) .B) < tStar := by
                have : ¬(tStar ≤ max (Function.update s.base.epoch P (s.base.epoch P + 1) .A)
                    (Function.update s.base.epoch P (s.base.epoch P + 1) .B)) := by
                  simpa [usedEpochGe, GameState.afterSend] using hu'
                omega
              have hge_le : max (s.base.epoch .A) (s.base.epoch .B) ≤
                  max (Function.update s.base.epoch P (s.base.epoch P + 1) .A)
                      (Function.update s.base.epoch P (s.base.epoch P + 1) .B) := by
                cases P <;> simp only [Function.update_self,
                  Function.update_of_ne (by decide : Party.B ≠ Party.A),
                  Function.update_of_ne (by decide : Party.A ≠ Party.B)] <;> omega
              unfold usedEpochGe; simp; omega
          · intro z hz
            simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
              pure_bind] at hz
            by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true
            · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
                mem_support_pure_iff] at hz
              rcases hz with rfl; exact ⟨hb, htab⟩
            · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
              rcases hz with rfl
              refine ⟨hb, fun hu' => htab ?_⟩
              have hlt' : max (Function.update s.base.epoch P (s.base.epoch P + 1) .A)
                  (Function.update s.base.epoch P (s.base.epoch P + 1) .B) < tStar := by
                have : ¬(tStar ≤ max (Function.update s.base.epoch P (s.base.epoch P + 1) .A)
                    (Function.update s.base.epoch P (s.base.epoch P + 1) .B)) := by
                  simpa [usedEpochGe, GameState.afterSend] using hu'
                omega
              have hge_le : max (s.base.epoch .A) (s.base.epoch .B) ≤
                  max (Function.update s.base.epoch P (s.base.epoch P + 1) .A)
                      (Function.update s.base.epoch P (s.base.epoch P + 1) .B) := by
                cases P <;> simp only [Function.update_self,
                  Function.update_of_ne (by decide : Party.B ≠ Party.A),
                  Function.update_of_ne (by decide : Party.A ≠ Party.B)] <;> omega
              unfold usedEpochGe; simp; omega
          · intro z hz
            simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
              pure_bind] at hz
            by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
            · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
                mem_support_pure_iff] at hz
              rcases hz with rfl; exact ⟨hb, htab⟩
            · have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
              have heq : s.base.epoch P + 1 = tStar := by
                have hne : (s.base.epoch P + 1 != tStar) = false := by
                  cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
                simpa [bne_iff_ne] using hne
              have hm := epoch_eq_max_of_canSend hcs
              have hnotU : usedEpochGe tStar s = false := by unfold usedEpochGe; simp; omega
              have hnil : q.table = [] := htab hnotU
              simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
                StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, StateT.run_bind, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, MACScheme.evalQuery,
                simulateQ_query_apply, prfOuter, QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, hb, hnil, List.lookup_nil, StateT.run_set, map_bind, map_pure, mem_support_bind_iff,
                mem_support_pure_iff] at hz
              rcases hz with ⟨r, _, I', _, rfl⟩
              refine ⟨rfl, fun hu' => ?_⟩
              have hge := max_update_self_ge (epoch := s.base.epoch) (P := P)
                (n := s.base.epoch P + 1)
              have : ¬(tStar ≤ max (Function.update s.base.epoch P (s.base.epoch P + 1) .A)
                  (Function.update s.base.epoch P (s.base.epoch P + 1) .B)) := by
                simpa [usedEpochGe, GameState.afterSend] using hu'
              omega
          · intro z hz
            simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
              pure_bind] at hz
            cases hcr : s.base.canReceive P
            · simp only [hcr, Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure,
                map_pure, mem_support_pure_iff] at hz
              rcases hz with rfl; exact ⟨hb, htab⟩
            · cases hm : s.base.lastMsg
              · simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
                  simulateQ_pure, map_pure, mem_support_pure_iff] at hz
                rcases hz with rfl; exact ⟨hb, htab⟩
              · rename_i T
                simp only [hcr, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                  StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, map_pure,
                  mem_support_pure_iff] at hz
                rcases hz with rfl
                refine ⟨hb, fun hu' => htab ?_⟩
                have hlt' : max (Function.update s.base.epoch P (s.base.epoch P + 1) .A)
                    (Function.update s.base.epoch P (s.base.epoch P + 1) .B) < tStar := by
                  have : ¬(tStar ≤ max (Function.update s.base.epoch P (s.base.epoch P + 1) .A)
                      (Function.update s.base.epoch P (s.base.epoch P + 1) .B)) := by
                    simpa [usedEpochGe, GameState.afterReceive] using hu'
                  omega
                have hge_le : max (s.base.epoch .A) (s.base.epoch .B) ≤
                    max (Function.update s.base.epoch P (s.base.epoch P + 1) .A)
                        (Function.update s.base.epoch P (s.base.epoch P + 1) .B) := by
                  cases P <;> simp only [Function.update_self,
                    Function.update_of_ne (by decide : Party.B ≠ Party.A),
                    Function.update_of_ne (by decide : Party.A ≠ Party.B)] <;> omega
                unfold usedEpochGe; simp; omega
          · intro z hz
            simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
              pure_bind] at hz
            by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;>
              simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, simulateQ_pure,
                map_pure, mem_support_pure_iff] at hz <;>
              rcases hz with rfl <;> exact ⟨hb, htab⟩
          · intro z hz
            simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
              StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hb, htab⟩
          · intro z hz
            simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind] at hz
            cases hst : (s.base.st P).2 <;>
              simp only [hst, StateT.run_pure, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
            · rcases hz with rfl; exact ⟨hb, htab⟩
            · by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
              · simp only [hch, ↓reduceIte] at hz
                cases hct : s.challCt <;>
                  simp only [hct, StateT.run_pure, simulateQ_pure, map_pure,
                    mem_support_pure_iff] at hz
                · rcases hz with rfl; exact ⟨hb, htab⟩
                · rename_i ct
                  by_cases heq : (T.2.2 == ct) = true <;>
                    simp only [heq, ↓reduceIte, Bool.false_eq_true, StateT.run_pure,
                      simulateQ_pure, map_pure, mem_support_pure_iff] at hz <;>
                    rcases hz with rfl <;> exact ⟨hb, htab⟩
              · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure,
                  map_pure, mem_support_pure_iff] at hz
                rcases hz with rfl; exact ⟨hb, htab⟩
        · rcases hI with ⟨hb, htab⟩
          dsimp only at hb htab
          rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
          · simp [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              lazyCustomImpl, prfOuter]
          · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              lazyCustomImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
            by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
            · simp [h1]
            · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
                StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
                simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, map_bind,
                map_pure]
              exact EvalDistEq.rfl
          · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              lazyCustomImpl, liftCkaImpl_run, CryptoGames.CKA.sendWithAdversaryCoinsImpl,
              QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
              pure_bind]
            by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true <;>
              simp [h1]
          · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              lazyCustomImpl, challKeyUnif, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind]
            by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
            · simp [h1]
            · have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
              have heq : s.base.epoch P + 1 = tStar := by
                have hne : (s.base.epoch P + 1 != tStar) = false := by
                  cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
                simpa [bne_iff_ne] using hne
              have hm := epoch_eq_max_of_canSend hcs
              have hnotU : usedEpochGe tStar s = false := by unfold usedEpochGe; simp; omega
              have hnil : q.table = [] := htab hnotU
              simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
                StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, StateT.run_bind, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, MACScheme.evalQuery,
                simulateQ_query_apply, prfOuter, QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, hb, hnil, List.lookup_nil, StateT.run_set, map_bind, map_pure]
              refine EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun I' => ?_
              cases hst : (s.base.st P).2 <;> simp [hst, hybridCkaScheme, mlkemEncapsTotal]
          · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              lazyCustomImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
            cases s.base.canReceive P <;> cases s.base.lastMsg <;> simp
          · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              lazyCustomImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
            by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;> simp [h1]
          · simp [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              lazyCustomImpl, revealDhExposureImpl]
          · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
              lazyCustomImpl, revealDhProbeImpl, QueryImpl.add_apply_inr, StateT.run_bind,
              StateT.run_get, pure_bind]
            cases (s.base.st P).2 with
            | ek _ => simp
            | dk _ =>
              by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
              · simp only [hch, ↓reduceIte]
                cases s.challCt with
                | none => simp
                | some ct =>
                  by_cases heq : (T.2.2 == ct) = true <;> simp [heq]
              · simp [hch]
      exact (EvalDistEq.bind_right _ hbody).trans
        (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _))
    exact hconst
  have hFalse : (spqrKdfPrf kdf).branch false (redSpqrKdfPrf D K kdf tStar A) =ᵈ
      lazyCustomBranch D K kdf tStar (challKeyRandAlways kdf) A := by
    unfold MACScheme.branch redSpqrKdfPrf lazyCustomBranch
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind]
    have hstep1 : (do
        let key ← ($ᵗ MlKemSS : ProbComp MlKemSS)
        let r ← (simulateQ prfOuter
          (liftProbTo (S := MACScheme.prfSpec Pt CKey)
            ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)))).run { key, b := false }
        Prod.fst <$> (simulateQ prfOuter
          ((simulateQ (redSpqrKdfPrfImpl D K kdf tStar) A).run'
            { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) r.1 false })).run r.2) =ᵈ
        (do
          let key ← ($ᵗ MlKemSS : ProbComp MlKemSS)
          let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
          (simulateQ (lazyCustomImpl D K kdf tStar (fun dh _ => pure (kdf dh key))) A).run'
            { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false }) := by
      refine EvalDistEq.bind_right _ fun key => ?_
      rw [simulateQ_stateT_liftProbTo]
      simp only [bind_map_left]
      refine EvalDistEq.bind_right _ fun k => ?_
      have hflat : Prod.fst <$> (simulateQ prfOuter
          ((simulateQ (redSpqrKdfPrfImpl D K kdf tStar) A).run'
            { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false })).run
            { key, b := false } =
          (simulateQ (prfOuter.mapStateTBase (redSpqrKdfPrfImpl D K kdf tStar)).flattenStateT A).run'
            ({ base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false },
             { key, b := false }) := by
        rw [QueryImpl.simulateQ_mapStateTBase_run']
        exact (OracleComp.simulateQ_flattenStateT_run' _ A _ _).symm
      rw [hflat]
      refine evalDistEq_simulateQ_run'_of_map _ _
        (fun p => p.2.key = key ∧ p.2.b = false) Prod.fst
        (fun t ⟨s, q⟩ hI => ?_)
        (fun t ⟨s, q⟩ hI => ?_)
        A ⟨rfl, rfl⟩
      · rcases hI with ⟨hk, hb⟩
        dsimp only at hk hb
        rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            QueryImpl.add_apply_inl, liftM_stateT_run, simulateQ_bind, simulateQ_pure,
            simulateQ_query_apply, prfOuter, StateT.run_bind, map_bind, mem_support_bind_iff] at hz
          rcases hz with ⟨w, hw, rfl⟩
          have hw2 := mem_support_liftTarget_ofLift_run hw
          exact ⟨hw2 ▸ hk, hw2 ▸ hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hk, hb⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, StateT.run_bind, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, map_bind, map_pure,
              mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, rfl⟩; exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true <;>
            simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz <;>
            rcases hz with rfl <;> exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact ⟨hk, hb⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, StateT.run_bind, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, MACScheme.evalQuery,
              simulateQ_query_apply, prfOuter, QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, hb, map_bind, map_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, rfl⟩; exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          cases hcr : s.base.canReceive P <;> simp only [hcr, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            simulateQ_pure, map_pure, mem_support_pure_iff] at hz
          · rcases hz with rfl; exact ⟨hk, hb⟩
          · cases hm : s.base.lastMsg <;> simp only [hm, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz <;>
              rcases hz with rfl <;> exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind] at hz
          by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;>
            simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, simulateQ_pure,
              map_pure, mem_support_pure_iff] at hz <;>
            rcases hz with rfl <;> exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            StateT.run_pure, pure_bind, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
          rcases hz with rfl; exact ⟨hk, hb⟩
        · intro z hz
          simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind] at hz
          cases hst : (s.base.st P).2 <;>
            simp only [hst, StateT.run_pure, simulateQ_pure, map_pure, mem_support_pure_iff] at hz
          · rcases hz with rfl; exact ⟨hk, hb⟩
          · by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
            · simp only [hch, ↓reduceIte] at hz
              cases hct : s.challCt <;>
                simp only [hct, StateT.run_pure, simulateQ_pure, map_pure,
                  mem_support_pure_iff] at hz
              · rcases hz with rfl; exact ⟨hk, hb⟩
              · rename_i ct
                by_cases heq : (T.2.2 == ct) = true <;>
                  simp only [heq, ↓reduceIte, Bool.false_eq_true, StateT.run_pure,
                    simulateQ_pure, map_pure, mem_support_pure_iff] at hz <;>
                  rcases hz with rfl <;> exact ⟨hk, hb⟩
            · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure,
                map_pure, mem_support_pure_iff] at hz
              rcases hz with rfl; exact ⟨hk, hb⟩
      · rcases hI with ⟨hk, hb⟩
        dsimp only at hk hb
        rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
        · simp [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            lazyCustomImpl, prfOuter]
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            lazyCustomImpl, liftCkaImpl_run, CryptoGames.CKA.sendImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
          · simp [h1]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind,
              simulateQ_pure, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, map_bind,
              map_pure]
            exact EvalDistEq.rfl
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            lazyCustomImpl, liftCkaImpl_run, CryptoGames.CKA.sendWithAdversaryCoinsImpl,
            QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
            pure_bind]
          by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true <;>
            simp [h1]
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
            StateT.run_get, pure_bind]
          by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
          · simp [h1]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
              StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, StateT.run_bind, prfOuter, simulateQ_stateT_liftProbTo, bind_map_left, MACScheme.evalQuery,
              simulateQ_query_apply, prfOuter, QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_get, spqrKdfPrf, hk, hb, map_bind, map_pure]
            refine EvalDistEq.bind_right _ fun r => ?_
            cases hst : (s.base.st P).2 <;> simp [hst, hybridCkaScheme, mlkemEncapsTotal]
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            lazyCustomImpl, liftCkaImpl_run, CryptoGames.CKA.receiveImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
          cases s.base.canReceive P <;> cases s.base.lastMsg <;> simp
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            lazyCustomImpl, liftCkaImpl_run, CryptoGames.CKA.corrImpl, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;> simp [h1]
        · simp [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            lazyCustomImpl, revealDhExposureImpl]
        · simp only [QueryImpl.flattenStateT_mapStateTBase_apply_run, redSpqrKdfPrfImpl,
            lazyCustomImpl, revealDhProbeImpl, QueryImpl.add_apply_inr, StateT.run_bind,
            StateT.run_get, pure_bind]
          cases (s.base.st P).2 with
          | ek _ => simp
          | dk _ =>
            by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
            · simp only [hch, ↓reduceIte]
              cases s.challCt with
              | none => simp
              | some ct =>
                by_cases heq : (T.2.2 == ct) = true <;> simp [heq]
            · simp [hch]
    refine hstep1.trans ?_
    refine (evalDistEq_bind_swap ($ᵗ MlKemSS : ProbComp MlKemSS)
        ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc)) _).trans ?_
    refine EvalDistEq.bind_right _ fun k => ?_
    refine eager_eq_lazy_single_use
      (lazyCustomImpl D K kdf tStar (challKeyRandAlways kdf))
      (fun ssStar => lazyCustomImpl D K kdf tStar (fun dh _ => pure (kdf dh ssStar)))
      (usedEpochGe tStar)
      (fun ssStar t s hu => ?_)
      (fun t s hu => ?_)
      A _ (by unfold usedEpochGe CryptoGames.CKA.initState; simp; omega)
    · have hge : tStar ≤ max (s.base.epoch .A) (s.base.epoch .B) := by
        simpa [usedEpochGe] using hu
      rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
      · refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inl] at hz
        rw [mem_support_liftTarget_ofLift_run hz]; exact hu
      · refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          simpa [usedEpochGe, GameState.afterSend] using
            max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
      · refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get,
          pure_bind] at hz
        by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          rcases hz with rfl
          simpa [usedEpochGe, GameState.afterSend] using
            max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
      · have href : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true := by
          cases hcs : s.base.canSend P
          · simp
          · have hm := epoch_eq_max_of_canSend hcs
            simp only [Bool.not_true, Bool.false_or, bne_iff_ne]; omega
        refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, href, ↓reduceIte], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, href, ↓reduceIte, StateT.run_pure,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        cases hcr : s.base.canReceive P <;> simp only [hcr, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hu
        · cases hm : s.base.lastMsg <;> simp only [hm, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          · rcases hz with rfl; exact hu
          · rcases hz with rfl
            simpa [usedEpochGe, GameState.afterReceive] using
              max_update_ge_of_ge (P := P) (n := s.base.epoch P + 1) hge (Nat.le_succ _)
      · refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
          rcases hz with rfl <;> exact hu
      · refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, revealDhProbeImpl, StateT.run_bind,
          StateT.run_get, pure_bind] at hz
        cases hst : (s.base.st P).2 <;> simp only [hst, StateT.run_pure, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hu
        · by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
          · simp only [hch, ↓reduceIte] at hz
            cases hct : s.challCt <;> simp only [hct, StateT.run_pure, mem_support_pure_iff] at hz
            · rcases hz with rfl; exact hu
            · rename_i ct
              by_cases heq : (T.2.2 == ct) = true <;>
                simp only [heq, ↓reduceIte, Bool.false_eq_true, StateT.run_pure,
                  mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact hu
          · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact hu
    · have hlt : max (s.base.epoch .A) (s.base.epoch .B) < tStar := by
        have : ¬(tStar ≤ max (s.base.epoch .A) (s.base.epoch .B)) := by
          simpa [usedEpochGe] using hu
        omega
      rcases t with u | (((((P | ⟨P, r⟩) | P) | P) | P) | P) | ⟨P, T⟩
      · left; intro _; refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inl] at hz
        rw [mem_support_liftTarget_ofLift_run hz]; exact hu
      · left; intro _; refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 == tStar) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_stateT_run,
            StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
            mem_support_pure_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          have hcs : s.base.canSend P = true := by cases h : s.base.canSend P <;> simp_all
          have hne : s.base.epoch P + 1 ≠ tStar := by intro heq; simp [heq] at h1
          have hm := epoch_eq_max_of_canSend hcs
          have hlt' := max_update_eq_of_le (P := P) (n := s.base.epoch P + 1) hlt (by omega)
          simp [usedEpochGe, GameState.afterSend, Nat.not_le.mpr hlt']
      · left; intro _; refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get,
          pure_bind] at hz
        by_cases h1 : (!(s.base.canSend P) || !decide (s.base.epoch P + 1 + 2 ≤ tStar)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          rcases hz with rfl
          have hle : s.base.epoch P + 1 + 2 ≤ tStar := by by_contra h; simp [h] at h1
          have hlt' := max_update_eq_of_le (P := P) (n := s.base.epoch P + 1) hlt (by omega)
          simp [usedEpochGe, GameState.afterSend, Nat.not_le.mpr hlt']
      · by_cases h1 : (!(s.base.canSend P) || s.base.epoch P + 1 != tStar) = true
        · left; intro ssStar
          refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte], fun z hz => ?_⟩
          simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, h1, ↓reduceIte, StateT.run_pure,
            mem_support_pure_iff] at hz
          rcases hz with rfl; exact hu
        · right
          have heq : s.base.epoch P + 1 = tStar := by
            have hne : (s.base.epoch P + 1 != tStar) = false := by
              cases h : (s.base.epoch P + 1 != tStar) <;> simp_all
            simpa [bne_iff_ne] using hne
          refine ⟨?_, fun ssStar z hz => ?_⟩
          · simp only [lazyCustomImpl, challKeyRandAlways, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, h1,
              Bool.false_eq_true, ↓reduceIte, liftM_stateT_run, StateT.run_set, StateT.run_pure,
              bind_assoc]
            exact evalDistEq_bind_swap ($ᵗ MlKemSS : ProbComp MlKemSS)
                ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc)) _
          · simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind, h1, Bool.false_eq_true, ↓reduceIte,
              liftM_stateT_run, StateT.run_set, StateT.run_pure, bind_assoc, mem_support_bind_iff,
              mem_support_pure_iff] at hz
            rcases hz with ⟨_, _, rfl⟩
            unfold usedEpochGe GameState.afterSend
            dsimp only
            have hge := max_update_self_ge (epoch := s.base.epoch) (P := P)
              (n := s.base.epoch P + 1)
            simp; omega
      · left; intro _; refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        cases hcr : s.base.canReceive P <;> simp only [hcr, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hu
        · cases hm : s.base.lastMsg <;> simp only [hm, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
          · rcases hz with rfl; exact hu
          · rcases hz with rfl
            have hcrEq : s.base.epoch P.other = s.base.epoch P + 1 := by
              simpa [GameState.canReceive] using hcr
            have hleOther := epoch_other_le_max (epoch := s.base.epoch) P
            have hlt' := max_update_eq_of_le (P := P) (n := s.base.epoch P + 1) hlt (by omega)
            simp [usedEpochGe, GameState.afterReceive, Nat.not_le.mpr hlt']
      · left; intro _; refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, liftCkaImpl_run,
          CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
        by_cases h1 : (s.base.allowCorr tStar || s.base.finished 1 tStar P) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz <;>
          rcases hz with rfl <;> exact hu
      · left; intro _; refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          revealDhExposureImpl, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hz
        rcases hz with rfl; exact hu
      · left; intro _; refine ⟨by simp only [lazyCustomImpl, QueryImpl.add_apply_inr], fun z hz => ?_⟩
        simp only [lazyCustomImpl, QueryImpl.add_apply_inr, revealDhProbeImpl, StateT.run_bind,
          StateT.run_get, pure_bind] at hz
        cases hst : (s.base.st P).2 <;> simp only [hst, StateT.run_pure, mem_support_pure_iff] at hz
        · rcases hz with rfl; exact hu
        · by_cases hch : isChallengeDkParty tStar s.base.epoch P = true
          · simp only [hch, ↓reduceIte] at hz
            cases hct : s.challCt <;> simp only [hct, StateT.run_pure, mem_support_pure_iff] at hz
            · rcases hz with rfl; exact hu
            · rename_i ct
              by_cases heq : (T.2.2 == ct) = true <;>
                simp only [heq, ↓reduceIte, Bool.false_eq_true, StateT.run_pure,
                  mem_support_pure_iff] at hz <;> rcases hz with rfl <;> exact hu
          · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
              mem_support_pure_iff] at hz
            rcases hz with rfl; exact hu
  rw [hTrue.evalDist_eq, hFalse.evalDist_eq]

end IntermediateGames

/-! ## 6. Main Broken-DH / Post-Quantum Branch Theorems -/

section MainTheorems

variable {Sc Pt CKey : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Sc] [SampleableType CKey]

/-- **Main Broken-DH / Post-Quantum Branch Theorem (Single-Epoch, All `tStar : ℕ`):**
Even when ALL classical DH scalars are unconditionally exposed via `revealDh` and the adversary
issues adaptive chosen-ciphertext probes via `probeDecaps`, an uncorrupted ML-KEM-768 epoch
(`Δ = 1`) produces an epoch key indistinguishable from uniform up to
`ε_mlkem_cca + ε_spqr_prf + δ_mlkem` via straight-line, non-rewinding reductions. -/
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
    rw [revealDhAdvantage_eq_boolDist]
    rw [← (lazyCustomBranch_unif_eq D K kdf tStar A).evalDist_eq,
      ← (lazyCustomBranch_real_eq D K kdf tStar A).evalDist_eq]
    have hEagReal := (eagerCustomBranch_eq_lazy D K kdf tStar ht (challKeyReal kdf) A).evalDist_eq
    have hEagRand := (eagerCustomBranch_eq_lazy D K kdf tStar ht (challKeyRandAlways kdf) A).evalDist_eq
    have htri := boolDist_triangle_three
      𝒟[lazyCustomBranch D K kdf tStar challKeyUnif A]
      𝒟[lazyCustomBranch D K kdf tStar (challKeyRandAlways kdf) A]
      𝒟[eagerCustomBranch D K kdf tStar (challKeyRandOnSome kdf) A]
      𝒟[eagerCustomBranch D K kdf tStar (challKeyReal kdf) A]
    have h3 := hop3_spqrKdfPrf D K kdf tStar ht A
    have h2 := hop2_encapsFailure D K kdf tStar ht δ_mlkem hCorr A
    have h1 := hop1_mlkemIndCca D K kdf tStar ht A
    rw [h3, ← hEagRand, h1] at htri
    rw [← hEagReal]
    calc _ ≤ (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf tStar A) +
              𝒟[eagerCustomBranch D K kdf tStar (challKeyRandAlways kdf) A].boolDist
                𝒟[eagerCustomBranch D K kdf tStar (challKeyRandOnSome kdf) A] +
              mlkemIndCcaAdvantage K (redMlKemCca D K kdf tStar A) := htri
      _ ≤ (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf tStar A) +
            δ_mlkem +
            mlkemIndCcaAdvantage K (redMlKemCca D K kdf tStar A) :=
          add_le_add_left (add_le_add_right h2 _) _
      _ = mlkemIndCcaAdvantage K (redMlKemCca D K kdf tStar A) +
            (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf tStar A) +
            δ_mlkem := by
          ac_rfl

/-- **Passive CKA Specialization (Post-Quantum Branch):** for any standard ACD19 `CKA.Adversary`
against `hybridCkaScheme D K kdf`, the advantage is bounded by `ε_mlkem_cca + ε_spqr_prf + δ_mlkem`
(with `0` decapsulation queries and `≤ 1` PRF query), requiring ZERO assumption on `D`. -/
theorem hybridCkaAdvantage_le_pq (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (tStar : ℕ)
    (A : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey) :
    CryptoGames.CKA.advantage (hybridCkaScheme D K kdf) 1 tStar A ≤
      mlkemIndCcaAdvantage K (redMlKemCca D K kdf tStar (liftToRevealDh A)) +
      (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf tStar (liftToRevealDh A)) +
      δ_mlkem := by
  rw [ckaAdvantage_eq_revealDhAdvantage_lift]
  exact revealDhAdvantage_le_pq D K kdf δ_mlkem hCorr tStar (liftToRevealDh A)

/-- **Concrete Signal SPQR V1 HKDF-SHA256 Broken-DH Corollary:** instantiating `kdf` with
`signalSpqrHybridKdf F encPt` (matching `spqrHkdfWith F ss.toList (encPt dh) chainAddEpochInfo 32`). -/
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

/-- **Concrete Signal SPQR V1 Chain-Order HKDF Corollary:** instantiating `kdf` with
`signalSpqrChainOrderKdf F encPt` (matching `Chain.addEpoch`'s `spqrHkdfWith F (encPt dh)
ss.toList chainAddEpochInfo 32` ordering). -/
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
