/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Prim -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.RoKemHopA
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5 one-key `Auth` `G3.6_send → G3.7_send` (`PrfChainKey` on ideal sends)

Provides reusable M5 deferred-sampling (`evalDist_defer_once_m5`), query-bounded projection
(`simulateQ_proj_bound_obs_m5`), one-shot challenge query-count
(`isQueryBoundP_runWithChalStepM5_once_plus_pred`), and `prepareAuthM5SendPrim` /
`finishAuthM5SendNoP` infrastructure, and proves the `G3.6_send → G3.7_send` chain-key PRF hop on
ideal sends (`authM5_hop_G3_6_G3_7_le`) with `prfCkSendReductionAuth1Key`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## Generic deferred-sampling, query-bounded projection, and one-shot right-query helpers -/

/-- Query-bounded state-projection equivalence: extends `simulateQ_proj_inv_obs_m5` with an
    `IsQueryBoundP oa pred k` counter so step hypotheses may assume `0 < k` on `pred` queries. -/
theorem simulateQ_proj_bound_obs_m5 {ι α St1 St2 : Type}
    {QSpec : OracleSpec.{0, 0} ι}
    (pred : (unifSpec + QSpec).Domain → Prop) [DecidablePred pred]
    (proj : St1 → St2)
    (Inv : Nat → St1 → Prop)
    (impl1 : QueryImpl QSpec (StateT St1 ProbComp))
    (impl2 : QueryImpl QSpec (StateT St2 ProbComp))
    (hInvMono : ∀ {k₁ k₂ st}, k₁ ≤ k₂ → Inv k₂ st → Inv k₁ st)
    (hStep : ∀ (gq : ι) (k : Nat) (st : St1), Inv k st →
      (pred (.inr gq) → 0 < k) →
      ((impl2 gq).run (proj st) = Prod.map id proj <$> (impl1 gq).run st) ∧
      (∀ x ∈ support ((impl1 gq).run st), Inv (if pred (.inr gq) then k - 1 else k) x.2))
    (oa : OracleComp (unifSpec + QSpec) α)
    (k : Nat) (hBound : OracleComp.IsQueryBoundP oa pred k)
    (st : St1) (hInv : Inv k st)
    (obs1 : α × St1 → ProbComp Bool)
    (obs2 : α × St2 → ProbComp Bool)
    (hObs : ∀ m (x : α × St1), Inv m x.2 → obs2 (x.1, proj x.2) = obs1 x) :
    let full1 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St1 ProbComp) + impl1
    let full2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) + impl2
    ((simulateQ full2 oa).run (proj st) >>= obs2) =
      ((simulateQ full1 oa).run st >>= obs1) := by
  intro full1 full2
  induction oa using OracleComp.inductionOn generalizing k st with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hObs k (a, st) hInv
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hBound
    rcases hBound with ⟨hFirst, hCont⟩
    rcases q with uq | gq
    · simp only [full1, full2, simulateQ_bind, StateT.run_bind, bind_assoc]
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
        StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, bind_assoc, pure_bind]
      congr 1; funext u
      by_cases hp : pred (.inl uq)
      · simp only [hp, ↓reduceIte] at hCont
        exact ih u (k - 1) (hCont u) st (hInvMono (Nat.sub_le k 1) hInv)
      · simp only [hp, ↓reduceIte] at hCont
        exact ih u k (hCont u) st hInv
    · have hPos : pred (.inr gq) → 0 < k := fun hp =>
        hFirst.elim (fun h => False.elim (h hp)) id
      obtain ⟨hStepEq, hStepSupp⟩ := hStep gq k st hInv hPos
      simp only [full1, full2, simulateQ_bind, StateT.run_bind, bind_assoc]
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
      rw [hStepEq, bind_map_left]
      refine bind_congr_of_support ((impl1 gq).run st) _ _ (fun x hx => ?_)
      exact ih x.1 (if pred (.inr gq) then k - 1 else k) (hCont x.1) x.2 (hStepSupp x hx)

/-- Deferred single-use sampling: pulling a challenge sample `D : ProbComp C` from before
    `simulateQ` down into the unique transition where `used st` flips from `false` to `true`
    preserves `evalDist` for any `Bool`-valued continuation. -/
theorem evalDist_defer_once_m5 {ι α St C : Type}
    {QSpec : OracleSpec.{0, 0} ι}
    (D : ProbComp C)
    (used : St → Bool)
    (Inv : St → Prop)
    (eager : C → QueryImpl QSpec (StateT St ProbComp))
    (lazy : QueryImpl QSpec (StateT St ProbComp))
    (hUsedStep : ∀ c gq st, Inv st → used st = true →
      (eager c gq).run st = (lazy gq).run st ∧
      (∀ x ∈ support ((lazy gq).run st), Inv x.2 ∧ used x.2 = true))
    (hUnusedStep : ∀ gq st, Inv st → used st = false →
      ((∀ c, (eager c gq).run st = (lazy gq).run st) ∧
       (∀ x ∈ support ((lazy gq).run st), Inv x.2 ∧ used x.2 = false)) ∨
      ((∀ (cont : QSpec.Range gq × St → ProbComp Bool),
          𝒟[D >>= fun c => (eager c gq).run st >>= cont] = 𝒟[(lazy gq).run st >>= cont]) ∧
       (∀ c, ∀ x ∈ support ((eager c gq).run st), Inv x.2 ∧ used x.2 = true) ∧
       (∀ x ∈ support ((lazy gq).run st), Inv x.2 ∧ used x.2 = true)))
    (oa : OracleComp (unifSpec + QSpec) α)
    (obs : α × St → ProbComp Bool) :
    let fullE := fun c =>
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + eager c
    let fullL :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + lazy
    (∀ st, Inv st → used st = true → ∀ c,
      ((simulateQ (fullE c) oa).run st >>= obs) = ((simulateQ fullL oa).run st >>= obs)) ∧
    (∀ st, Inv st → used st = false →
      𝒟[D >>= fun c => (simulateQ (fullE c) oa).run st >>= obs] =
        𝒟[(simulateQ fullL oa).run st >>= obs]) := by
  intro fullE fullL
  have hAfter : ∀ (oa' : OracleComp (unifSpec + QSpec) α) (st : St),
      Inv st → used st = true → ∀ c,
      ((simulateQ (fullE c) oa').run st >>= obs) = ((simulateQ fullL oa').run st >>= obs) := by
    intro oa'
    induction oa' using OracleComp.inductionOn with
    | pure a => intro st _ _ _; rfl
    | query_bind q mx ih =>
      intro st hI hU c
      rcases q with uq | gq
      · simp only [fullE, fullL, simulateQ_bind, StateT.run_bind, bind_assoc]
        simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
          OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
          StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, bind_assoc, pure_bind]
        congr 1; funext u; exact ih u st hI hU c
      · obtain ⟨hEq, hSupp⟩ := hUsedStep c gq st hI hU
        simp only [fullE, fullL, simulateQ_bind, StateT.run_bind, bind_assoc]
        simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
          OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
        rw [hEq]
        refine bind_congr_of_support ((lazy gq).run st) _ _ (fun x hx => ?_)
        exact ih x.1 x.2 (hSupp x hx).1 (hSupp x hx).2 c
  refine ⟨hAfter oa, ?_⟩
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st _ _
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact OracleComp.evalDist_bind_const D (obs (a, st))
  | query_bind q mx ih =>
    intro st hI hU
    rcases q with uq | gq
    · have hL : (D >>= fun c => (simulateQ (fullE c) (liftM (OracleSpec.query (Sum.inl uq)) >>= mx)).run st >>= obs) =
          (D >>= fun c => liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
            (simulateQ (fullE c) (mx u)).run st >>= obs) := by
        refine bind_congr fun c => ?_
        simp only [fullE, simulateQ_bind, StateT.run_bind, bind_assoc]
        simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
          OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
          StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, bind_assoc, pure_bind]
        rfl
      have hR : ((simulateQ fullL (liftM (OracleSpec.query (Sum.inl uq)) >>= mx)).run st >>= obs) =
          (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
            (simulateQ fullL (mx u)).run st >>= obs) := by
        simp only [fullL, simulateQ_bind, StateT.run_bind, bind_assoc]
        simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
          OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
          StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, bind_assoc, pure_bind]
        rfl
      rw [hL, hR, OracleComp.evalDist_bind_bind_swap D]
      apply OracleComp.evalDist_bind_congr_of_support
      intro u _
      exact ih u st hI hU
    · have hL : (D >>= fun c => (simulateQ (fullE c) (liftM (OracleSpec.query (Sum.inr gq)) >>= mx)).run st >>= obs) =
          (D >>= fun c => (eager c gq).run st >>= fun x =>
            (simulateQ (fullE c) (mx x.1)).run x.2 >>= obs) := by
        congr 1; funext c
        simp only [fullE, simulateQ_bind, StateT.run_bind, bind_assoc]
        simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
          OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
        rfl
      have hR : ((simulateQ fullL (liftM (OracleSpec.query (Sum.inr gq)) >>= mx)).run st >>= obs) =
          ((lazy gq).run st >>= fun x => (simulateQ fullL (mx x.1)).run x.2 >>= obs) := by
        simp only [fullL, simulateQ_bind, StateT.run_bind, bind_assoc]
        simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
          OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
        rfl
      rw [hL, hR]
      rcases hUnusedStep gq st hI hU with ⟨hEq, hSupp⟩ | ⟨hDist, hSuppE, _⟩
      · have hL' : (D >>= fun c => (eager c gq).run st >>= fun x =>
              (simulateQ (fullE c) (mx x.1)).run x.2 >>= obs) =
            (D >>= fun c => (lazy gq).run st >>= fun x =>
              (simulateQ (fullE c) (mx x.1)).run x.2 >>= obs) := by
          congr 1; funext c; rw [hEq c]
        rw [hL', OracleComp.evalDist_bind_bind_swap D]
        apply OracleComp.evalDist_bind_congr_of_support
        intro x hx
        exact ih x.1 x.2 (hSupp x hx).1 (hSupp x hx).2
      · have hL' : (D >>= fun c => (eager c gq).run st >>= fun x =>
              (simulateQ (fullE c) (mx x.1)).run x.2 >>= obs) =
            (D >>= fun c => (eager c gq).run st >>= fun x =>
              (simulateQ fullL (mx x.1)).run x.2 >>= obs) := by
          congr 1; funext c
          exact bind_congr_of_support ((eager c gq).run st) _ _ (fun x hx =>
            hAfter (mx x.1) x.2 (hSuppE c x hx).1 (hSuppE c x hx).2 c)
        rw [hL']
        exact hDist (fun x => (simulateQ fullL (mx x.1)).run x.2 >>= obs)

/-- Query bound for a `runWithChalStepM5` runner that makes at most 1 right query on each `pred`
    query and at most 1 additional right query across the entire execution (guarded by a monotone
    `fired : St → Bool` flag). -/
theorem isQueryBoundP_runWithChalStepM5_once_plus_pred {ι ιC α St : Type}
    {QSpec : OracleSpec.{0, 0} ι} {CSpec : OracleSpec.{0, 0} ιC}
    (step : (q : ι) → St → OracleComp (PrimBaseSpec + CSpec) (QSpec.Range q × St))
    (pred : (unifSpec + QSpec).Domain → Prop) [DecidablePred pred]
    (fired : St → Bool)
    (hPredHit : ∀ q st, pred (.inr q) →
      OracleComp.IsQueryBoundP (step q st) (fun q => q.isRight = true) 1 ∧
      (fired st = true → ∀ x ∈ support (step q st), fired x.2 = true))
    (hNonPredFired : ∀ q st, ¬ pred (.inr q) → fired st = true →
      OracleComp.IsQueryBoundP (step q st) (fun q => q.isRight = true) 0 ∧
      (∀ x ∈ support (step q st), fired x.2 = true))
    (hNonPredUnfired : ∀ q st, ¬ pred (.inr q) → fired st = false →
      OracleComp.IsQueryBoundP (step q st) (fun q => q.isRight = true) 0 ∨
      (OracleComp.IsQueryBoundP (step q st) (fun q => q.isRight = true) 1 ∧
       ∀ x ∈ support (step q st), fired x.2 = true))
    (oa : OracleComp (unifSpec + QSpec) α) :
    ∀ (n : Nat), OracleComp.IsQueryBoundP oa pred n →
      ∀ st, OracleComp.IsQueryBoundP (runWithChalStepM5 step oa st)
        (fun q => q.isRight = true) (if fired st then n else n + 1) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ st
    rw [runWithChalStepM5_pure]
    exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  | query_bind q k ih =>
    intro n hq st
    rw [isQueryBoundP_query_bind_iff] at hq
    rcases hq with ⟨hFirst, hCont⟩
    rcases q with uq | gq
    · rw [runWithChalStepM5_query_bind_inl]
      by_cases hp : pred (.inl uq)
      · have hPos : 0 < n := hFirst.elim (fun h => False.elim (h hp)) id
        simp only [hp, ↓reduceIte] at hCont
        refine (isQueryBoundP_bind (isQueryBoundP_embedPrim_right (embedUnif _))
          (fun u _ => ih u (n - 1) (hCont u) st)).mono ?_
        cases fired st <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [hp, ↓reduceIte] at hCont
        refine (isQueryBoundP_bind (isQueryBoundP_embedPrim_right (embedUnif _))
          (fun u _ => ih u n (hCont u) st)).mono ?_
        cases fired st <;> simp
    · rw [runWithChalStepM5_query_bind_inr]
      by_cases hp : pred (.inr gq)
      · have hPos : 0 < n := hFirst.elim (fun h => False.elim (h hp)) id
        simp only [hp, ↓reduceIte] at hCont
        obtain ⟨hB, hF⟩ := hPredHit gq st hp
        cases hf : fired st
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine (isQueryBoundP_bind hB (fun x _ => ?_)).mono (show 1 + n ≤ n + 1 by omega)
          refine (ih x.1 (n - 1) (hCont x.1) x.2).mono ?_
          cases fired x.2 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
        · simp only [↓reduceIte]
          refine (isQueryBoundP_bind hB (fun x hx => ?_)).mono (show 1 + (n - 1) ≤ n by omega)
          have hF' := hF hf x hx
          simpa [hF'] using ih x.1 (n - 1) (hCont x.1) x.2
      · simp only [hp, ↓reduceIte] at hCont
        cases hf : fired st
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hNonPredUnfired gq st hp hf with h0 | ⟨h1, hF⟩
          · refine (isQueryBoundP_bind h0 (fun x _ => ?_)).mono (show 0 + (n + 1) ≤ n + 1 by omega)
            refine (ih x.1 n (hCont x.1) x.2).mono ?_
            cases fired x.2 <;> simp
          · refine (isQueryBoundP_bind h1 (fun x hx => ?_)).mono (show 1 + n ≤ n + 1 by omega)
            have hF' := hF x hx
            simpa [hF'] using ih x.1 n (hCont x.1) x.2
        · simp only [↓reduceIte]
          obtain ⟨h0, hF⟩ := hNonPredFired gq st hp hf
          refine (isQueryBoundP_bind h0 (fun x hx => ?_)).mono (show 0 + n ≤ n by omega)
          have hF' := hF x hx
          simpa [hF'] using ih x.1 n (hCont x.1) x.2

/-! ## Shared `prepareAuthM5SendPrim` and `finishAuthM5SendNoP` -/

/-- Primitive-free pure state update completing an accepted M5 `send` step (definitionally equal
    to `finishAuthM5Send P` for any `P : Primitives`). -/
@[expose] def finishAuthM5SendNoP {S : Setup}
    (sid : SessionId S) (uEntry : PrincipalEntry)
    (peerPrincipal? : Option (Nat × PrincipalEntry)) (isFreshPeer isIdealSend : Bool)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool)
    (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes)
    (deriveMessageKeys : MessageKeys) (ad aeadCt msgPlain : Bytes)
    (roCache' : List (Bytes × DRKey))
    (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (mst : AuthM5State S) : AuthResponse × AuthM5State S :=
  let hst := mst.hyb
  let st := hst.base
  let hdr : HandshakeHdr := {
    ikAPk   := uEntry.ikAPk
    ekAPk   := ekAPk
    spkId   := bundle.spkId
    opkId?  := bundle.opkB?.map Prod.fst
    pqspkId := bundle.pqspkId
    kemCt   := kemCt
  }
  let wireMsg : PreKeyMsg := {
    hdr          := hdr
    ephAPk       := ephAPk
    pqRatchetMsg := pqRatchetMsg
    aeadCt       := aeadCt
  }
  let sessEntry : AuthInitiatorEntry S := {
    sid         := sid
    peerIkPk    := bundle.ikB
    peerSpkPk   := bundle.spkB
    peerOpkPk?  := bundle.opkB?.map Prod.snd
    peerPqspkPk := bundle.pqspkB
    spkHonest   := spkHon
    opkHonest   := opkHon
    pqspkHonest := pqspkHon
    ekASk       := ekASk
    ephASk      := ephASk
    fresh       := isFreshPeer
    challenged  := isFreshPeer && (m0 != m1)
  }
  let (sentOPK', sentNoOPK') :=
    match peerPrincipal?, bundle.opkB? with
    | some (_, pEntry), some (_, opkPk) =>
      let ev : SentOPKEvent := {
        a0 := uEntry.ikAPk, b0 := pEntry.ikAPk, sb := bundle.spkB, ob := opkPk,
        a1 := ekAPk, pk1 := bundle.pqspkB, ct := kemCt, m := msgPlain, matched := false
      }
      (ev :: st.sentOPKEvents, st.sentNoOPKEvents)
    | some (_, pEntry), none =>
      let ev : SentNoOPKEvent := {
        a0 := uEntry.ikAPk, b0 := pEntry.ikAPk, sb := bundle.spkB,
        a1 := ekAPk, pk1 := bundle.pqspkB, ct := kemCt, m := msgPlain, matched := false
      }
      (st.sentOPKEvents, ev :: st.sentNoOPKEvents)
    | none, _ => (st.sentOPKEvents, st.sentNoOPKEvents)
  let initRec : _root_.SignalPqxdh.Security.InitKemRecord S := {
    sid     := sid
    pqspkPk := bundle.pqspkB
    kemCt   := kemCt
    kemSs   := ss
  }
  let idealSessions' :=
    if isIdealSend then
      let idealEntry : IdealAuthSession S := {
        sid               := sid
        ikAPk             := uEntry.ikAPk
        peerIkPk          := bundle.ikB
        peerSpkPk         := bundle.spkB
        peerOpkPk?        := bundle.opkB?.map Prod.snd
        ekAPk             := ekAPk
        peerPqspkPk       := bundle.pqspkB
        kemCt             := kemCt
        ephAPk            := ephAPk
        spqrSalt?         := spqrSalt?
        pqRatchetMsg      := pqRatchetMsg
        ad                := ad
        aeadCt            := aeadCt
        msgPlain          := msgPlain
        drKey             := drKey
        rk1               := rk1
        ck1_0             := ck1_0
        mkSeed            := mkSeed
        ck1_1             := ck1_1
        deriveMessageKeys := deriveMessageKeys
      }
      idealEntry :: hst.idealSessions
    else
      hst.idealSessions
  let mst' : AuthM5State S :=
    { mst with
      hyb := { hst with
        base := { st with
          sessions         := sessEntry :: st.sessions
          usedSendSessions := sid :: st.usedSendSessions
          sentOPKEvents    := sentOPK'
          sentNoOPKEvents  := sentNoOPK'
          roCache          := roCache'
          rootRoCache      := rootRoCache' }
        initKemRecs   := initRec :: hst.initKemRecs
        idealSessions := idealSessions' } }
  if peerPrincipal?.isSome then
    (.sendFreshResp wireMsg, mst')
  else
    (.sendUnfreshResp drKey rk1 ck1_1 wireMsg, mst')

theorem finishAuthM5SendNoP_eq {S : Setup} (P : Primitives) :
    @finishAuthM5SendNoP S = @finishAuthM5Send S P := rfl

/-- Intermediate result of an M5 `send` step after sampling `drKey`, `rk1`, `ck1_0` (with
    `idealRkSend = true`), right before computing `(mkSeed, ck1_1)`, `spqrInitSend`,
    `deriveMessageKeys`, and `aeadEnc`. -/
structure PreparedAuthM5Send (S : Setup) where
  sid            : SessionId S
  uEntry         : PrincipalEntry
  peerPrincipal? : Option (Nat × PrincipalEntry)
  isFreshPeer    : Bool
  isIdealSend    : Bool
  bundle         : PreKeyBundleInput
  m0             : Bytes
  m1             : Bytes
  ekASk          : Bytes
  ekAPk          : Bytes
  ss             : Bytes
  kemCt          : Bytes
  ephASk         : Bytes
  ephAPk         : Bytes
  spqrCoins      : Bytes
  spkHon         : Bool
  opkHon         : Bool
  pqspkHon       : Bool
  drKey          : DRKey
  rk1            : Bytes
  ck1_0          : Bytes
  msgPlain       : Bytes
  roCache'       : List (Bytes × DRKey)
  rootRoCache'   : List ((Bytes × Bytes) × (Bytes × Bytes))

@[expose] def sampleSendDrKeyPrim (isIdeal : Bool) (roCache : List (Bytes × DRKey))
    (secrets : Bytes) : OracleComp PrimBaseSpec (DRKey × List (Bytes × DRKey)) :=
  if isIdeal then do
    let dk ← embedUnif sampleDRKey96
    pure (dk, roCache)
  else
    embedUnif (AuthSubHops1to3.evalHkdfRoPure roCache secrets)

@[expose] def sampleSendDrKeyPure (P : Primitives) (isIdeal : Bool)
    (roCache : List (Bytes × DRKey)) (secrets : Bytes) :
    ProbComp (DRKey × List (Bytes × DRKey)) :=
  if isIdeal then do
    let dk ← sampleDRKey96
    pure (dk, roCache)
  else
    evalHkdfOrRo true P roCache secrets

theorem primBounded_sampleSendDrKeyPrim (isIdeal : Bool) (roCache : List (Bytes × DRKey))
    (secrets : Bytes) :
    PrimBounded (sampleSendDrKeyPrim isIdeal roCache secrets) 0 := by
  unfold sampleSendDrKeyPrim
  cases isIdeal
  · exact primBounded_embedUnif _ 0
  · exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)

theorem simulateQ_sampleSendDrKeyPrim (P : Primitives) (isIdeal : Bool)
    (roCache : List (Bytes × DRKey)) (secrets : Bytes) :
    simulateQ (primBaseImpl P) (sampleSendDrKeyPrim isIdeal roCache secrets) =
      sampleSendDrKeyPure P isIdeal roCache secrets := by
  unfold sampleSendDrKeyPrim sampleSendDrKeyPure
  cases isIdeal
  · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_embedUnif]
    unfold AuthSubHops1to3.evalHkdfRoPure evalHkdfOrRo
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]

@[expose] def sampleSendRkPrim (isIdeal : Bool)
    (rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes))) (rk dh : Bytes) :
    OracleComp PrimBaseSpec ((Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))) :=
  if isIdeal then do
    let r ← embedUnif sampleBytes32
    let c ← embedUnif sampleBytes32
    pure ((r, c), rootRoCache)
  else
    embedUnif (AuthSubHops1to3.evalRootKdfRoPure rootRoCache rk dh)

@[expose] def sampleSendRkPure (P : Primitives) (isIdeal : Bool)
    (rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes))) (rk dh : Bytes) :
    ProbComp ((Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))) :=
  if isIdeal then do
    let r ← sampleBytes32
    let c ← sampleBytes32
    pure ((r, c), rootRoCache)
  else
    evalRootKdfOrRo true P rootRoCache rk dh

theorem primBounded_sampleSendRkPrim (isIdeal : Bool)
    (rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes))) (rk dh : Bytes) :
    PrimBounded (sampleSendRkPrim isIdeal rootRoCache rk dh) 0 := by
  unfold sampleSendRkPrim
  cases isIdeal
  · exact primBounded_embedUnif _ 0
  · refine primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)

theorem simulateQ_sampleSendRkPrim (P : Primitives) (isIdeal : Bool)
    (rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes))) (rk dh : Bytes) :
    simulateQ (primBaseImpl P) (sampleSendRkPrim isIdeal rootRoCache rk dh) =
      sampleSendRkPure P isIdeal rootRoCache rk dh := by
  unfold sampleSendRkPrim sampleSendRkPure
  cases isIdeal
  · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_embedUnif]
    unfold AuthSubHops1to3.evalRootKdfRoPure evalRootKdfOrRo
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]

@[expose] def evalSendDh4Prim (ekASk : Bytes) (opkB? : Option (UInt32 × Bytes)) :
    OracleComp PrimBaseSpec (Option Bytes) :=
  match opkB? with
  | none => pure none
  | some (_, opkPk) => do
    let d ← primQ (.x25519 ekASk opkPk)
    pure (some d)

theorem primBounded_evalSendDh4Prim (ekASk : Bytes) (opkB? : Option (UInt32 × Bytes)) :
    PrimBounded (evalSendDh4Prim ekASk opkB?) 1 := by
  unfold evalSendDh4Prim
  cases opkB? with
  | none => exact primBounded_pure'
  | some p =>
    rcases p with ⟨_, opkPk⟩; dsimp only
    exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)

theorem simulateQ_evalSendDh4Prim (P : Primitives) (ekASk : Bytes) (opkB? : Option (UInt32 × Bytes)) :
    simulateQ (primBaseImpl P) (evalSendDh4Prim ekASk opkB?) =
      pure (opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) := by
  unfold evalSendDh4Prim
  cases opkB? with
  | none => rfl
  | some p =>
    rcases p with ⟨_, opkPk⟩; dsimp only
    rw [simulateQ_bind, simulateQ_primQ_x25519, pure_bind, simulateQ_pure]; rfl

@[expose] def prepareAuthM5SendPrim (checkAuth idealFreshAead : Bool) (S : Setup)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) : OracleComp PrimBaseSpec (Option (PreparedAuthM5Send S)) := do
  let st := mst.hyb.base
  if checkAuth && st.hasWonAuth then return none
  else if m0.length != m1.length then return none
  else if st.usedSendSessions.contains sid then return none
  else
    match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => return none
    | some (_, uEntry) =>
      let peerPrincipal? ← findHonestPrincipalPrim S st.principals bundle.ikB
      let isFreshPeer : Bool :=
        match peerPrincipal? with
        | some (_, pEntry) => !pEntry.corrupted
        | none             => false
      if !isFreshPeer && m0 != m1 then return none
      else
        let msgPlain :=
          if isFreshPeer then
            if idealFreshAead then m0 else (if st.secb then m1 else m0)
          else m0
        let koskOk ← koskBundleOkPrim S st.principals st.spkBundles st.opkEntries st.advKeys bundle
        if !koskOk then return none
        else
          let ekASk ← embedUnif sampleScalar32
          let kemCoins ← embedUnif sampleCoins32
          let ephASk ← embedUnif sampleScalar32
          let spqrCoins ← embedUnif sampleCoins32
          let sigPkB ← resolveSigPkPrim S st.principals bundle.ikB
          let vSpk ← primQ (.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig)
          let vPq ← primQ (.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig)
          if !(vSpk && vPq) then return none
          else
            match ← primQ (.kemEncaps bundle.pqspkB kemCoins) with
            | none => return none
            | some (ss, kemCt) =>
              let ekAPk ← primQ (.x25519Base ekASk)
              let (spkHon, opkHon, pqspkHon) ←
                AuthSubHops1to3.checkBundleProvenanceExactPrim S st.principals st.spkBundles st.opkEntries bundle
              let spkHonIdeal ← checkBundleSpkHonIdealPrim S st.principals st.spkBundles bundle
              let isIdealSend : Bool :=
                isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
              let dh1 ← primQ (.x25519 uEntry.secIKA0 bundle.spkB)
              let dh2 ← primQ (.x25519 ekASk bundle.ikB)
              let dh3 ← primQ (.x25519 ekASk bundle.spkB)
              let dh4? ← evalSendDh4Prim ekASk bundle.opkB?
              let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
              let drPair ← sampleSendDrKeyPrim isIdealSend st.roCache secrets
              let drKey := drPair.1
              let roCache' := drPair.2
              let ephAPk ← primQ (.x25519Base ephASk)
              let dhRatchet ← primQ (.x25519 ephASk bundle.spkB)
              let rkPair ← sampleSendRkPrim isIdealSend st.rootRoCache drKey.rootKey dhRatchet
              let rk1 := rkPair.1.1
              let ck1_0 := rkPair.1.2
              let rootRoCache' := rkPair.2
              return some {
                sid := sid, uEntry := uEntry, peerPrincipal? := peerPrincipal?,
                isFreshPeer := isFreshPeer, isIdealSend := isIdealSend, bundle := bundle,
                m0 := m0, m1 := m1, ekASk := ekASk, ekAPk := ekAPk, ss := ss, kemCt := kemCt,
                ephASk := ephASk, ephAPk := ephAPk, spqrCoins := spqrCoins,
                spkHon := spkHon, opkHon := opkHon, pqspkHon := pqspkHon,
                drKey := drKey, rk1 := rk1, ck1_0 := ck1_0, msgPlain := msgPlain,
                roCache' := roCache', rootRoCache' := rootRoCache' }

@[expose] def prepareAuthM5SendPure (checkAuth idealFreshAead : Bool) {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) : ProbComp (Option (PreparedAuthM5Send S)) := do
  let st := mst.hyb.base
  if checkAuth && st.hasWonAuth then return none
  else if m0.length != m1.length then return none
  else if st.usedSendSessions.contains sid then return none
  else
    match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => return none
    | some (_, uEntry) =>
      let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
      let isFreshPeer : Bool :=
        match peerPrincipal? with
        | some (_, pEntry) => !pEntry.corrupted
        | none             => false
      if !isFreshPeer && m0 != m1 then return none
      else
        let msgPlain :=
          if isFreshPeer then
            if idealFreshAead then m0 else (if st.secb then m1 else m0)
          else m0
        if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
          return none
        else
          let ekASk ← sampleScalar32
          let kemCoins ← sampleCoins32
          let ephASk ← sampleScalar32
          let spqrCoins ← sampleCoins32
          let sigPkB := resolveSigPk P st.principals bundle.ikB
          if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
               P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
            return none
          else
            match P.kemEncaps bundle.pqspkB kemCoins with
            | none => return none
            | some (ss, kemCt) =>
              let ekAPk := P.x25519Base ekASk
              let (spkHon, opkHon, pqspkHon) :=
                checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle
              let spkHonIdeal := checkBundleSpkHonIdeal P st.principals st.spkBundles bundle
              let isIdealSend : Bool :=
                isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
              let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
              let dh2 := P.x25519 ekASk bundle.ikB
              let dh3 := P.x25519 ekASk bundle.spkB
              let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
              let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
              let drPair ← sampleSendDrKeyPure P isIdealSend st.roCache secrets
              let drKey := drPair.1
              let roCache' := drPair.2
              let ephAPk := P.x25519Base ephASk
              let dhRatchet := P.x25519 ephASk bundle.spkB
              let rkPair ← sampleSendRkPure P isIdealSend st.rootRoCache drKey.rootKey dhRatchet
              let rk1 := rkPair.1.1
              let ck1_0 := rkPair.1.2
              let rootRoCache' := rkPair.2
              return some {
                sid := sid, uEntry := uEntry, peerPrincipal? := peerPrincipal?,
                isFreshPeer := isFreshPeer, isIdealSend := isIdealSend, bundle := bundle,
                m0 := m0, m1 := m1, ekASk := ekASk, ekAPk := ekAPk, ss := ss, kemCt := kemCt,
                ephASk := ephASk, ephAPk := ephAPk, spqrCoins := spqrCoins,
                spkHon := spkHon, opkHon := opkHon, pqspkHon := pqspkHon,
                drKey := drKey, rk1 := rk1, ck1_0 := ck1_0, msgPlain := msgPlain,
                roCache' := roCache', rootRoCache' := rootRoCache' }

theorem primBounded_prepareAuthM5SendPrim (checkAuth idealFreshAead : Bool) (S : Setup)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) :
    PrimBounded (prepareAuthM5SendPrim checkAuth idealFreshAead S sid u bundle m0 m1 mst)
      (S.N_dh * 18 + 13) := by
  unfold prepareAuthM5SendPrim; dsimp only
  cases (checkAuth && mst.hyb.base.hasWonAuth)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (m0.length != m1.length)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (mst.hyb.base.usedSendSessions.contains sid)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => exact primBounded_pure'
        | some up =>
          rcases up with ⟨_, uEntry⟩; dsimp only
          refine primBounded_bind_le (S.N_dh * 16 + 13)
            (primBounded_findHonestPrincipalPrim S mst.hyb.base.principals bundle.ikB)
            (fun peerPrincipal? => ?_) (by omega)
          cases (!(match peerPrincipal? with | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine primBounded_bind_le (S.N_dh * 10 + 10)
              (primBounded_koskBundleOkPrim S mst.hyb.base.principals mst.hyb.base.spkBundles
                mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle)
              (fun koskOk => ?_) (by omega)
            cases koskOk
            · exact primBounded_pure'
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine primBounded_bind_le (S.N_dh * 10 + 10) (primBounded_embedUnif _ 0) (fun ekASk => ?_) (by omega)
              refine primBounded_bind_le (S.N_dh * 10 + 10) (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
              refine primBounded_bind_le (S.N_dh * 10 + 10) (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
              refine primBounded_bind_le (S.N_dh * 10 + 10) (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
              refine primBounded_bind_le (S.N_dh * 8 + 10)
                (primBounded_resolveSigPkPrim S mst.hyb.base.principals bundle.ikB) (fun _ => ?_) (by omega)
              refine primBounded_bind_le (S.N_dh * 8 + 9) (primBounded_primQ _) (fun vSpk => ?_) (by omega)
              refine primBounded_bind_le (S.N_dh * 8 + 8) (primBounded_primQ _) (fun vPq => ?_) (by omega)
              cases (vSpk && vPq)
              · exact primBounded_pure'
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                refine primBounded_bind_le (S.N_dh * 8 + 7) (primBounded_primQ _) (fun km => ?_) (by omega)
                cases km with
                | none => exact primBounded_pure'
                | some kmPair =>
                  rcases kmPair with ⟨ss, kemCt⟩; dsimp only
                  refine primBounded_bind_le (S.N_dh * 8 + 6) (primBounded_primQ _) (fun _ => ?_) (by omega)
                  refine primBounded_bind_le (S.N_dh * 4 + 6)
                    (primBounded_checkBundleProvenanceExactPrim_m5 S mst.hyb.base.principals
                      mst.hyb.base.spkBundles mst.hyb.base.opkEntries bundle) (fun _ => ?_) (by omega)
                  refine primBounded_bind_le 6
                    (primBounded_checkBundleSpkHonIdealPrim_m5 S mst.hyb.base.principals
                      mst.hyb.base.spkBundles bundle) (fun _ => ?_) (by omega)
                  refine primBounded_bind_le 5 (primBounded_primQ _) (fun _ => ?_) (by omega)
                  refine primBounded_bind_le 4 (primBounded_primQ _) (fun _ => ?_) (by omega)
                  refine primBounded_bind_le 3 (primBounded_primQ _) (fun _ => ?_) (by omega)
                  refine primBounded_bind_le 2 (primBounded_evalSendDh4Prim ekASk bundle.opkB?) (fun _ => ?_) (by omega)
                  refine primBounded_bind_le 2 (primBounded_sampleSendDrKeyPrim _ _ _) (fun _ => ?_) (by omega)
                  refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
                  refine primBounded_bind_le 0 (primBounded_primQ _) (fun _ => ?_) (by omega)
                  exact primBounded_bind_le 0 (primBounded_sampleSendRkPrim _ _ _ _) (fun _ => primBounded_pure') (by omega)
          · exact primBounded_pure'
      · exact primBounded_pure'
    · exact primBounded_pure'
  · exact primBounded_pure'

theorem simulateQ_prepareAuthM5SendPrim (checkAuth idealFreshAead : Bool) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) (hV : ValidAuthM5 S P mst)
    (hAdv : ValidAdvKeysPow8 P mst.hyb.base.advKeys) :
    simulateQ (primBaseImpl P) (prepareAuthM5SendPrim checkAuth idealFreshAead S sid u bundle m0 m1 mst) =
      prepareAuthM5SendPure checkAuth idealFreshAead P sid u bundle m0 m1 mst := by
  unfold prepareAuthM5SendPrim prepareAuthM5SendPure; dsimp only
  cases (checkAuth && mst.hyb.base.hasWonAuth)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (m0.length != m1.length)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (mst.hyb.base.usedSendSessions.contains sid)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => rfl
        | some up =>
          rcases up with ⟨_, uEntry⟩; dsimp only
          rw [simulateQ_bind,
            simulateQ_findHonestPrincipalPrim S P mst.hyb.base.principals bundle.ikB hV.principals_le,
            pure_bind]
          cases (!(match findHonestPrincipal P mst.hyb.base.principals bundle.ikB with
              | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [simulateQ_bind,
              simulateQ_koskBundleOkPrim S P mst.hyb.base.principals mst.hyb.base.spkBundles
                mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle
                hV.principals_le hV.spkBundles_le hV.opkEntries_le hAdv,
              pure_bind]
            cases koskBundleOk P mst.hyb.base.principals mst.hyb.base.spkBundles
                mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle
            · rfl
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [simulateQ_bind, simulateQ_embedUnif]; refine bind_congr fun ekASk => ?_
              rw [simulateQ_bind, simulateQ_embedUnif]; refine bind_congr fun kemCoins => ?_
              rw [simulateQ_bind, simulateQ_embedUnif]; refine bind_congr fun ephASk => ?_
              rw [simulateQ_bind, simulateQ_embedUnif]; refine bind_congr fun spqrCoins => ?_
              rw [simulateQ_bind,
                simulateQ_resolveSigPkPrim S P mst.hyb.base.principals bundle.ikB hV.principals_le,
                pure_bind, simulateQ_bind, simulateQ_primQ_sigVerify, pure_bind,
                simulateQ_bind, simulateQ_primQ_sigVerify, pure_bind]
              cases (P.sigVerify (resolveSigPk P mst.hyb.base.principals bundle.ikB)
                    (encodeEC bundle.spkB) bundle.spkSig &&
                  P.sigVerify (resolveSigPk P mst.hyb.base.principals bundle.ikB)
                    (encodeKEM bundle.pqspkB) bundle.pqspkSig)
              · rfl
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [simulateQ_bind, simulateQ_primQ_kemEncaps, pure_bind]
                cases P.kemEncaps bundle.pqspkB kemCoins with
                | none => rfl
                | some kmPair =>
                  rcases kmPair with ⟨ss, kemCt⟩; dsimp only
                  rw [simulateQ_bind, simulateQ_primQ_x25519Base, pure_bind,
                    simulateQ_bind,
                    simulateQ_checkBundleProvenanceExactPrim_m5 S P mst.hyb.base.principals
                      mst.hyb.base.spkBundles mst.hyb.base.opkEntries bundle
                      hV.principals_le hV.opkEntries_le,
                    pure_bind, simulateQ_bind,
                    simulateQ_checkBundleSpkHonIdealPrim_m5 S P mst.hyb.base.principals
                      mst.hyb.base.spkBundles bundle hV.principals_le hV.spkBundles_le,
                    pure_bind, simulateQ_bind, simulateQ_primQ_x25519, pure_bind,
                    simulateQ_bind, simulateQ_primQ_x25519, pure_bind,
                    simulateQ_bind, simulateQ_primQ_x25519, pure_bind,
                    simulateQ_bind, simulateQ_evalSendDh4Prim P ekASk bundle.opkB?, pure_bind,
                    simulateQ_bind, simulateQ_sampleSendDrKeyPrim]
                  refine bind_congr fun dkp => ?_
                  rw [simulateQ_bind, simulateQ_primQ_x25519Base, pure_bind,
                    simulateQ_bind, simulateQ_primQ_x25519, pure_bind,
                    simulateQ_bind, simulateQ_sampleSendRkPrim]
                  refine bind_congr fun rkp => rfl
          · rfl
      · rfl
    · rfl
  · rfl

theorem prepareAuthM5SendPure_cache (checkAuth idealFreshAead : Bool) {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) :
    prepareAuthM5SendPure checkAuth idealFreshAead P sid u bundle m0 m1 (cacheAuthAdvKeysM5 P mst) =
      prepareAuthM5SendPure checkAuth idealFreshAead P sid u bundle m0 m1 mst := by
  unfold prepareAuthM5SendPure cacheAuthAdvKeysM5; dsimp only
  rw [koskBundleOk_cacheM5]

theorem prepareAuthM5SendPure_notUsed (checkAuth idealFreshAead : Bool) {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) {p : PreparedAuthM5Send S}
    (hp : some p ∈ support (prepareAuthM5SendPure checkAuth idealFreshAead P sid u bundle m0 m1 mst)) :
    p.sid = sid ∧ mst.hyb.base.usedSendSessions.contains sid = false := by
  unfold prepareAuthM5SendPure at hp; dsimp only at hp
  cases h1 : (checkAuth && mst.hyb.base.hasWonAuth)
  · rw [h1] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
    cases h2 : (m0.length != m1.length)
    · rw [h2] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
      cases h3 : mst.hyb.base.usedSendSessions.contains sid
      · rw [h3] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
        cases hU : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => rw [hU] at hp; simp only [support_pure, Set.mem_singleton_iff] at hp; cases hp
        | some up =>
          rw [hU] at hp; dsimp only at hp
          cases h4 : (!(match findHonestPrincipal P mst.hyb.base.principals bundle.ikB with
              | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1))
          · rw [h4] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
            cases h5 : koskBundleOk P mst.hyb.base.principals mst.hyb.base.spkBundles
                mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle
            · rw [h5] at hp; simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; cases hp
            · rw [h5] at hp; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                MonadAttach.mem_support_bind] at hp
              rcases hp with ⟨_, _, _, _, _, _, _, _, hp⟩
              cases h6 : (P.sigVerify (resolveSigPk P mst.hyb.base.principals bundle.ikB)
                    (encodeEC bundle.spkB) bundle.spkSig &&
                  P.sigVerify (resolveSigPk P mst.hyb.base.principals bundle.ikB)
                    (encodeKEM bundle.pqspkB) bundle.pqspkSig)
              · rw [h6] at hp; simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; cases hp
              · rw [h6] at hp; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                cases hK : P.kemEncaps bundle.pqspkB _ with
                | none => rw [hK] at hp; simp only [support_pure, Set.mem_singleton_iff] at hp; cases hp
                | some km =>
                  rcases km with ⟨ss, kemCt⟩
                  rw [hK] at hp; dsimp only at hp
                  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
                  rcases hp with ⟨_, _, _, _, hEq⟩
                  injection hEq with hP; subst hP
                  exact ⟨rfl, rfl⟩
          · rw [h4] at hp; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; cases hp
      · rw [h3] at hp; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; cases hp
    · rw [h2] at hp; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; cases hp
  · rw [h1] at hp; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; cases hp

theorem primQueryBudget_ge_m5 (S : Setup) (b : QueryBudget) :
    b.q_total * (S.N_dh * 26 + 18) + S.N_dh * 5 ≤ primQueryBudget S b := by
  unfold primQueryBudget
  have h1 : S.N_dh * 26 + 18 ≤ 16 * (5 * S.N_dh + S.N_sess_tot + 12) := by omega
  have h2 : S.N_dh * 5 ≤ 16 * (5 * S.N_dh + S.N_sess_tot + 12) := by omega
  have h3 : b.q_total * (S.N_dh * 26 + 18) ≤
      b.q_total * (16 * (5 * S.N_dh + S.N_sess_tot + 12)) := Nat.mul_le_mul_left _ h1
  calc b.q_total * (S.N_dh * 26 + 18) + S.N_dh * 5
      ≤ b.q_total * (16 * (5 * S.N_dh + S.N_sess_tot + 12)) +
          16 * (5 * S.N_dh + S.N_sess_tot + 12) := Nat.add_le_add h3 h2
    _ = 16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) := by ring

/-! ## Hop `G3.6_send → G3.7_send`: `PrfChainKey` on ideal send sessions -/

/-- State for the `G3.6_send → G3.7_send` chain-key PRF cutoff and reduction. -/
structure AuthM5CkState (S : Setup) where
  mst       : AuthM5State S
  sendCount : Nat := 0

@[expose] def AuthM5CkState.empty (S : Setup) (secb : Bool) : AuthM5CkState S :=
  { mst := AuthM5State.empty S secb, sendCount := 0 }

/-- Erases `ck1_0` from all stored `IdealAuthSession` entries. -/
@[expose] def clearIdealCk1_0 {S : Setup} (mst : AuthM5State S) : AuthM5State S :=
  { mst with
    hyb := { mst.hyb with
      idealSessions := mst.hyb.idealSessions.map (fun s => { s with ck1_0 := [] }) } }

@[simp] theorem clearIdealCk1_0_idem {S : Setup} (mst : AuthM5State S) :
    clearIdealCk1_0 (clearIdealCk1_0 mst) = clearIdealCk1_0 mst := by
  unfold clearIdealCk1_0; simp [List.map_map, Function.comp_def]

/-- Samples `(mkSeed, ck1_1)` for an M5 send in the `PrfChainKey` reduction over `PrimBaseSpec`. -/
@[expose] def sampleCkSendPrim {S : Setup} (idx sendCount : Nat)
    (mkSeedChal ck1_1Chal : Bytes) (p : PreparedAuthM5Send S) :
    OracleComp PrimBaseSpec (Bytes × Bytes) :=
  if p.isIdealSend then
    if sendCount < idx then do
      let ms ← embedUnif sampleBytes32
      let cn ← embedUnif sampleBytes32
      pure (ms, cn)
    else if sendCount == idx then
      pure (mkSeedChal, ck1_1Chal)
    else do
      let ms ← primQ (.chainKdfSeed p.ck1_0)
      let cn ← primQ (.chainKdfNext p.ck1_0)
      pure (ms, cn)
  else do
    let ms ← primQ (.chainKdfSeed p.ck1_0)
    let cn ← primQ (.chainKdfNext p.ck1_0)
    pure (ms, cn)

/-- Samples `(mkSeed, ck1_1)` for an M5 send in the pure `PrfChainKey` cutoff game. -/
@[expose] def sampleCkSendPure {S : Setup} (P : Primitives) (idx sendCount : Nat)
    (chal? : Option (Bytes × Bytes)) (p : PreparedAuthM5Send S) :
    ProbComp (Bytes × Bytes) :=
  if p.isIdealSend then
    if sendCount < idx then do
      let ms ← sampleBytes32
      let cn ← sampleBytes32
      pure (ms, cn)
    else if sendCount == idx then
      match chal? with
      | some pair => pure pair
      | none => pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)
    else
      pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)
  else
    pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)

theorem primBounded_sampleCkSendPrim {S : Setup} (idx sendCount : Nat)
    (mkSeedChal ck1_1Chal : Bytes) (p : PreparedAuthM5Send S) :
    PrimBounded (sampleCkSendPrim idx sendCount mkSeedChal ck1_1Chal p) 2 := by
  unfold sampleCkSendPrim
  split
  · split
    · refine primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
      exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)
    · split
      · exact primBounded_pure'
      · refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
        exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)
  · refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)

theorem simulateQ_sampleCkSendPrim {S : Setup} (P : Primitives) (idx sendCount : Nat)
    (mkSeedChal ck1_1Chal : Bytes) (p : PreparedAuthM5Send S) :
    simulateQ (primBaseImpl P) (sampleCkSendPrim idx sendCount mkSeedChal ck1_1Chal p) =
      sampleCkSendPure P idx sendCount (some (mkSeedChal, ck1_1Chal)) p := by
  unfold sampleCkSendPrim sampleCkSendPure
  split
  · split
    · simp only [simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]
    · split
      · rfl
      · rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
          simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind]; rfl
  · rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind]; rfl

/-- Completes a prepared M5 send with a chosen `(mkSeed, ck1_1)` pair under `.g3_6_send`/`.g3_7_send`
    message-key derivation (`deriveMsgKeys mkSeed spqrSalt?`, `idealMkSend = false`). -/
@[expose] def finishPreparedSendCkPrim {S : Setup} (p : PreparedAuthM5Send S)
    (mkSeed ck1_1 : Bytes) (mst : AuthM5State S) :
    OracleComp PrimBaseSpec (AuthResponse × AuthM5State S) := do
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { mst.hyb with base := { mst.hyb.base with
        roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
  match ← primQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) with
  | none => return (.noneResp, mstPersisted)
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let deriveMessageKeys ← primQ (.deriveMsgKeys mkSeed spqrSalt?)
    let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
    let aeadCt ← primQ (.aeadEnc deriveMessageKeys ad p.msgPlain)
    return finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
      p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
      p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
      mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt p.msgPlain
      p.roCache' p.rootRoCache' mst

@[expose] def finishPreparedSendCkPure {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mkSeed ck1_1 : Bytes) (mst : AuthM5State S) : AuthResponse × AuthM5State S :=
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { mst.hyb with base := { mst.hyb.base with
        roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
  match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none => (.noneResp, mstPersisted)
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
    let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
    let aeadCt := P.aeadEnc deriveMessageKeys ad p.msgPlain
    finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
      p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
      p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
      mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt p.msgPlain
      p.roCache' p.rootRoCache' mst

theorem primBounded_finishPreparedSendCkPrim {S : Setup} (p : PreparedAuthM5Send S)
    (mkSeed ck1_1 : Bytes) (mst : AuthM5State S) :
    PrimBounded (finishPreparedSendCkPrim p mkSeed ck1_1 mst) 3 := by
  unfold finishPreparedSendCkPrim
  refine primBounded_bind_le 2 (primBounded_primQ _) (fun r => ?_) (by omega)
  cases r with
  | none => exact primBounded_pure'
  | some sp =>
    rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
    refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)

theorem simulateQ_finishPreparedSendCkPrim {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mkSeed ck1_1 : Bytes) (mst : AuthM5State S) :
    simulateQ (primBaseImpl P) (finishPreparedSendCkPrim p mkSeed ck1_1 mst) =
      pure (finishPreparedSendCkPure P p mkSeed ck1_1 mst) := by
  unfold finishPreparedSendCkPrim finishPreparedSendCkPure
  rw [simulateQ_bind, simulateQ_primQ_spqrInitSend_m5, pure_bind]
  cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none => rfl
  | some sp =>
    rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
    rw [simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_aeadEnc_m5, pure_bind]
    rfl

/-- Helper for the tail (`spqrInitRecv` + `deriveMsgKeys` + `aeadDec`) of `.g3_7_send` recv. -/
@[expose] def finishRecvScheduleG3_7TailPrim {S : Setup}
    (drKey : DRKey) (rk1 mkSeed ck1_1 ad pqRatchetMsg aeadCt : Bytes)
    (rc' : List (Bytes × DRKey))
    (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    OracleComp PrimBaseSpec (AuthM5RecvScheduleRes S) :=
  primQ (.spqrInitRecv drKey.pqrKey pqRatchetMsg) >>= fun sp? =>
    match sp? with
    | none => pure (none, rc', rrc', irc', mkc')
    | some (_, spqrSalt?) =>
      primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk =>
        primQ (.aeadDec mk ad aeadCt) >>= fun pt? =>
          match pt? with
          | none => pure (none, rc', rrc', irc', mkc')
          | some pt => pure (some (drKey, rk1, ck1_1, pt), rc', rrc', irc', mkc')

theorem primBounded_finishRecvScheduleG3_7TailPrim {S : Setup}
    (drKey : DRKey) (rk1 mkSeed ck1_1 ad pqRatchetMsg aeadCt : Bytes)
    (rc' : List (Bytes × DRKey))
    (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    PrimBounded (finishRecvScheduleG3_7TailPrim drKey rk1 mkSeed ck1_1 ad pqRatchetMsg aeadCt
      rc' rrc' irc' mkc') 3 := by
  unfold finishRecvScheduleG3_7TailPrim
  refine primBounded_bind_le 2 (primBounded_primQ _) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact primBounded_pure'
  | some sp =>
    rcases sp with ⟨_, spqrSalt?⟩; dsimp only
    refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_primQ _)
      (fun r => by cases r <;> exact primBounded_pure') (by omega)

theorem simulateQ_finishRecvScheduleG3_7TailPrim {S : Setup} (P : Primitives)
    (drKey : DRKey) (rk1 mkSeed ck1_1 ad pqRatchetMsg aeadCt : Bytes)
    (rc' : List (Bytes × DRKey))
    (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    simulateQ (primBaseImpl P) (finishRecvScheduleG3_7TailPrim drKey rk1 mkSeed ck1_1 ad
        pqRatchetMsg aeadCt rc' rrc' irc' mkc') =
      (match P.spqrInitRecv drKey.pqrKey pqRatchetMsg with
       | none => pure (none, rc', rrc', irc', mkc')
       | some (_, spqrSalt?) =>
         match P.aeadDec (P.deriveMsgKeys mkSeed spqrSalt?) ad aeadCt with
         | none => pure (none, rc', rrc', irc', mkc')
         | some pt => pure (some (drKey, rk1, ck1_1, pt), rc', rrc', irc', mkc')) := by
  unfold finishRecvScheduleG3_7TailPrim
  rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
  cases P.spqrInitRecv drKey.pqrKey pqRatchetMsg with
  | none => rfl
  | some sp =>
    rcases sp with ⟨_, spqrSalt?⟩; dsimp only
    rw [simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind]
    cases P.aeadDec (P.deriveMsgKeys mkSeed spqrSalt?) ad aeadCt <;> rfl

/-- Evaluates the `.g3_7_send` receive schedule over `PrimBaseSpec`. -/
@[expose] def evalAuthM5RecvScheduleG3_7Prim {S : Setup}
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S) :
    OracleComp PrimBaseSpec (AuthM5RecvScheduleRes S) :=
  let st := mst.hyb.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      finishRecvScheduleG3_7TailPrim drKey s.rk1 s.mkSeed s.ck1_1 p.ad p.msg.pqRatchetMsg
        p.msg.aeadCt st.roCache st.rootRoCache mst.idealRootCache mst.mkSaltCache
    else
      embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun rIrc =>
        primQ (.chainKdfSeed rIrc.1.2) >>= fun mkSeed =>
          primQ (.chainKdfNext rIrc.1.2) >>= fun ck1_1 =>
            finishRecvScheduleG3_7TailPrim drKey rIrc.1.1 mkSeed ck1_1 p.ad p.msg.pqRatchetMsg
              p.msg.aeadCt st.roCache st.rootRoCache rIrc.2 mst.mkSaltCache
  | none =>
    embedUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets) >>= fun rDr =>
      embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache rDr.1.rootKey p.dhRatchet) >>= fun rRk =>
        primQ (.chainKdfSeed rRk.1.2) >>= fun mkSeed =>
          primQ (.chainKdfNext rRk.1.2) >>= fun ck1_1 =>
            finishRecvScheduleG3_7TailPrim rDr.1 rRk.1.1 mkSeed ck1_1 p.ad p.msg.pqRatchetMsg
              p.msg.aeadCt rDr.2 rRk.2 mst.idealRootCache mst.mkSaltCache

theorem primBounded_evalAuthM5RecvScheduleG3_7Prim {S : Setup}
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S) :
    PrimBounded (evalAuthM5RecvScheduleG3_7Prim mst p) 5 := by
  unfold evalAuthM5RecvScheduleG3_7Prim; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only
    cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
      refine primBounded_bind_le 4 (primBounded_primQ _) (fun _ => ?_) (by omega)
      refine primBounded_bind_le 3 (primBounded_primQ _) (fun _ => ?_) (by omega)
      exact primBounded_finishRecvScheduleG3_7TailPrim _ _ _ _ _ _ _ _ _ _ _
    · simp only [↓reduceIte]
      exact primBounded_mono (primBounded_finishRecvScheduleG3_7TailPrim _ _ _ _ _ _ _ _ _ _ _) (by omega)
  | none =>
    dsimp only
    refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
    refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
    refine primBounded_bind_le 4 (primBounded_primQ _) (fun _ => ?_) (by omega)
    refine primBounded_bind_le 3 (primBounded_primQ _) (fun _ => ?_) (by omega)
    exact primBounded_finishRecvScheduleG3_7TailPrim _ _ _ _ _ _ _ _ _ _ _

theorem simulateQ_evalAuthM5RecvScheduleG3_7Prim {S : Setup} (P : Primitives)
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S)
    (hMatch : p.matchedSess? = mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr))
    (hSameEph : p.sameEph = match p.matchedSess? with
      | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk
      | none => false)
    (hDhR : p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk)
    (hAd : p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg) :
    simulateQ (primBaseImpl P) (evalAuthM5RecvScheduleG3_7Prim mst p) =
      evalAuthM5RecvSchedule .g3_7_send P mst p.kEntry p.bEntry p.opkPk? p.secrets p.msg := by
  unfold evalAuthM5RecvScheduleG3_7Prim evalAuthM5RecvSchedule
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
    AuthM5Stage.forcedNone]
  rw [← hMatch, ← hDhR, ← hAd]
  cases hm : p.matchedSess? with
  | none =>
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [simulateQ_bind, simulateQ_embedUnif]
    have h1 : AuthSubHops1to3.evalHkdfRoPure mst.hyb.base.roCache p.secrets =
        evalHkdfOrRo true P mst.hyb.base.roCache p.secrets := by
      unfold AuthSubHops1to3.evalHkdfRoPure evalHkdfOrRo
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [h1]; refine bind_congr fun dkp => ?_
    rw [simulateQ_bind, simulateQ_embedUnif]
    have h2 : AuthSubHops1to3.evalRootKdfRoPure mst.hyb.base.rootRoCache dkp.1.rootKey p.dhRatchet =
        evalRootKdfOrRo true P mst.hyb.base.rootRoCache dkp.1.rootKey p.dhRatchet := by
      unfold AuthSubHops1to3.evalRootKdfRoPure evalRootKdfOrRo
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [h2]; refine bind_congr fun rkp => ?_
    rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind,
      simulateQ_finishRecvScheduleG3_7TailPrim]; rfl
  | some s =>
    rw [hm] at hSameEph; dsimp only at hSameEph; rw [hSameEph]; clear hSameEph
    cases hE : (P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk)
    · simp only [hE, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnif, pure_bind]
      refine bind_congr fun rkp => ?_
      rw [simulateQ_primQ_chainKdfSeed_m5, pure_bind,
        simulateQ_primQ_chainKdfNext_m5, pure_bind,
        simulateQ_finishRecvScheduleG3_7TailPrim]; rfl
    · simp only [hE, ↓reduceIte, Bool.false_eq_true, pure_bind, simulateQ_finishRecvScheduleG3_7TailPrim]; rfl

/-- `PrimBaseSpec` step of the `PrfChainKey` send-side reduction at target send index `idx` with
    challenge pair `(mkSeedChal, ck1_1Chal)`. -/
@[expose] def prfCkSendStepPrim (S : Setup) (idx : Nat) (mkSeedChal ck1_1Chal : Bytes)
    (q : AuthQuery S) (ckSt : AuthM5CkState S) :
    OracleComp PrimBaseSpec (AuthResponse × AuthM5CkState S) := do
  let mst := ckSt.mst
  match q with
  | .sendOPK u i bundle m0 m1 =>
    let ckSt' := { ckSt with sendCount := ckSt.sendCount + 1 }
    if bundle.opkB?.isNone then return (.noneResp, ckSt')
    else
      match ← prepareAuthM5SendPrim true false S (.sendOPK u i) u bundle m0 m1 mst with
      | none => return (.noneResp, ckSt')
      | some p =>
        let pair ← sampleCkSendPrim idx ckSt.sendCount mkSeedChal ck1_1Chal p
        let (resp, mst') ← finishPreparedSendCkPrim p pair.1 pair.2 mst
        return (resp, { mst := mst', sendCount := ckSt.sendCount + 1 })
  | .sendNoOPK u i bundle m0 m1 =>
    let ckSt' := { ckSt with sendCount := ckSt.sendCount + 1 }
    if bundle.opkB?.isSome then return (.noneResp, ckSt')
    else
      match ← prepareAuthM5SendPrim true false S (.sendNoOPK u i) u bundle m0 m1 mst with
      | none => return (.noneResp, ckSt')
      | some p =>
        let pair ← sampleCkSendPrim idx ckSt.sendCount mkSeedChal ck1_1Chal p
        let (resp, mst') ← finishPreparedSendCkPrim p pair.1 pair.2 mst
        return (resp, { mst := mst', sendCount := ckSt.sendCount + 1 })
  | .recvOPK k j o msg =>
    match ← prepareAuthM5RecvOPKPrim true S k j o msg mst with
    | none => return (.noneResp, ckSt)
    | some p =>
      let schedRes ← evalAuthM5RecvScheduleG3_7Prim { mst with hyb := p.hstDec } p
      let (resp, mst') ← p.tag.finishPrim true schedRes
      return (resp, { ckSt with mst := mst' })
  | .recvNoOPK k j l msg =>
    match ← prepareAuthM5RecvNoOPKPrim true S k j l msg mst with
    | none => return (.noneResp, ckSt)
    | some p =>
      let schedRes ← evalAuthM5RecvScheduleG3_7Prim { mst with hyb := p.hstDec } p
      let (resp, mst') ← p.tag.finishPrim true schedRes
      return (resp, { ckSt with mst := mst' })
  | q_other => do
    let (resp, mst') ← stepAuthM5OtherPrim true S q_other mst
    return (resp, { ckSt with mst := mst' })

/-- Send-side `PrfChainKey` reduction for `G3.6_send → G3.7_send`. -/
@[expose] def prfCkSendReductionAuth1Key (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfCkAdv where
  dist mkSeedChal ck1_1Chal := do
    let idx ← embedUnif (sampleIndexRange S.N_send_tot)
    let secb ← embedUnif ($ᵗ Bool)
    let (b', finalSt) ← runWithPrimStepM5
      (prfCkSendStepPrim S idx mkSeedChal ck1_1Chal) A.1.run (AuthM5CkState.empty S secb)
    finalizeAuthM5Prim S true secb b' finalSt.mst
  q_prf := 1
  q_prim := primQueryBudget S b

private theorem primBounded_prfCkSendStepPrim (S : Setup) (idx : Nat) (mkSeedChal ck1_1Chal : Bytes)
    (q : AuthQuery S) (ckSt : AuthM5CkState S) :
    PrimBounded (prfCkSendStepPrim S idx mkSeedChal ck1_1Chal q ckSt) (S.N_dh * 26 + 18) := by
  unfold prfCkSendStepPrim; dsimp only
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split; · exact primBounded_pure'
    refine primBounded_bind_le 5
      (primBounded_prepareAuthM5SendPrim true false S _ u bundle m0 m1 ckSt.mst) (fun p? => ?_) (by omega)
    cases p? with
    | none => exact primBounded_pure'
    | some p =>
      dsimp only
      refine primBounded_bind_le 3 (primBounded_sampleCkSendPrim idx ckSt.sendCount mkSeedChal ck1_1Chal p) (fun pair => ?_) (by omega)
      exact primBounded_bind_le 0 (primBounded_finishPreparedSendCkPrim p pair.1 pair.2 ckSt.mst) (fun _ => primBounded_pure') (by omega)
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    dsimp only
    refine primBounded_bind_le (S.N_dh * 12 + 5)
      (by first | exact primBounded_prepareAuthM5RecvOPKPrim true S k j o msg ckSt.mst
                | exact primBounded_prepareAuthM5RecvNoOPKPrim true S k j l msg ckSt.mst)
      (fun p? => ?_) (by omega)
    cases p? with
    | none => exact primBounded_pure'
    | some p =>
      dsimp only
      refine primBounded_bind_le (S.N_dh * 12)
        (primBounded_evalAuthM5RecvScheduleG3_7Prim { ckSt.mst with hyb := p.hstDec } p) (fun schedRes => ?_) (by omega)
      exact primBounded_bind_le 0 (primBounded_authM5RecvTag_finishPrim true p.tag schedRes) (fun _ => primBounded_pure') (by omega)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    dsimp only
    exact primBounded_bind_le 0 (primBounded_stepAuthM5OtherPrim true S _ ckSt.mst)
      (fun _ => primBounded_pure') (by omega)

theorem prfCkSendReductionAuth1Key_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfCkSendReductionAuth1Key S b A).Bounded := by
  intro mkSeedChal ck1_1Chal
  change PrimBounded ((prfCkSendReductionAuth1Key S b A).dist mkSeedChal ck1_1Chal) (primQueryBudget S b)
  unfold prfCkSendReductionAuth1Key; dsimp only
  refine primBounded_bind_le (primQueryBudget S b) (primBounded_embedUnif _ 0) (fun idx => ?_) (by omega)
  refine primBounded_bind_le (primQueryBudget S b) (primBounded_embedUnif _ 0) (fun secb => ?_) (by omega)
  refine primBounded_bind_le (S.N_dh * 5)
    (primBounded_runWithPrimStepM5 (prfCkSendStepPrim S idx mkSeedChal ck1_1Chal)
      (S.N_dh * 26 + 18) (primBounded_prfCkSendStepPrim S idx mkSeedChal ck1_1Chal)
      A.1.run b.q_total A.2.2.2.2.2.1 (AuthM5CkState.empty S secb))
    (fun res => primBounded_finalizeAuthM5Prim S true secb res.1 res.2.mst)
    (primQueryBudget_ge_m5 S b)

/-! ### Pure cutoff game and reduction soundness for `G3.6_send → G3.7_send` -/

/-- Pure `ProbComp` step of the `G3.6_send → G3.7_send` cutoff game with threshold `idx` and
    optional injected challenge pair `(mkSeedChal, ck1_1Chal)` at `sendCount == idx`. -/
@[expose] def authM5CkCutStep (S : Setup) (P : Primitives) (idx : Nat)
    (chal? : Option (Bytes × Bytes)) (q : AuthQuery S) (ckSt : AuthM5CkState S) :
    ProbComp (AuthResponse × AuthM5CkState S) := do
  let mst := ckSt.mst
  match q with
  | .sendOPK u i bundle m0 m1 =>
    let ckSt' := { ckSt with sendCount := ckSt.sendCount + 1 }
    if bundle.opkB?.isNone then return (.noneResp, ckSt')
    else
      match ← prepareAuthM5SendPure true false P (.sendOPK u i) u bundle m0 m1 mst with
      | none => return (.noneResp, ckSt')
      | some p =>
        let pair ← sampleCkSendPure P idx ckSt.sendCount chal? p
        let r := finishPreparedSendCkPure P p pair.1 pair.2 mst
        return (r.1, { mst := r.2, sendCount := ckSt.sendCount + 1 })
  | .sendNoOPK u i bundle m0 m1 =>
    let ckSt' := { ckSt with sendCount := ckSt.sendCount + 1 }
    if bundle.opkB?.isSome then return (.noneResp, ckSt')
    else
      match ← prepareAuthM5SendPure true false P (.sendNoOPK u i) u bundle m0 m1 mst with
      | none => return (.noneResp, ckSt')
      | some p =>
        let pair ← sampleCkSendPure P idx ckSt.sendCount chal? p
        let r := finishPreparedSendCkPure P p pair.1 pair.2 mst
        return (r.1, { mst := r.2, sendCount := ckSt.sendCount + 1 })
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure true P k j o msg mst with
    | none => return (.noneResp, ckSt)
    | some p =>
      let schedRes ← evalAuthM5RecvSchedule .g3_7_send P { mst with hyb := p.hstDec }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg
      let r := p.tag.finishPure true P schedRes
      return (r.1, { ckSt with mst := r.2 })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure true P k j l msg mst with
    | none => return (.noneResp, ckSt)
    | some p =>
      let schedRes ← evalAuthM5RecvSchedule .g3_7_send P { mst with hyb := p.hstDec }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg
      let r := p.tag.finishPure true P schedRes
      return (r.1, { ckSt with mst := r.2 })
  | q_other => do
    let r ← authM5Step .g3_7_send true S P q_other mst
    return (r.1, { ckSt with mst := r.2 })

@[expose] def authM5CkCutImpl (S : Setup) (P : Primitives) (idx : Nat)
    (chal? : Option (Bytes × Bytes)) :
    QueryImpl (authSpec S) (StateT (AuthM5CkState S) ProbComp) :=
  fun q => StateT.mk (authM5CkCutStep S P idx chal? q)

@[expose] def authM5CkCutExp (S : Setup) (P : Primitives) (idx : Nat)
    (chal? : Option (Bytes × Bytes)) (A : AuthAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let fullImpl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CkState S) ProbComp) +
    authM5CkCutImpl S P idx chal?
  let (b', finalSt) ← (simulateQ fullImpl A.run).run (AuthM5CkState.empty S secb)
  finalizeAuthM5 S P true secb b' finalSt.mst

private theorem authM5CkCutStep_sendCount_eq (S : Setup) (P : Primitives) (idx : Nat)
    (chal? : Option (Bytes × Bytes)) (q : AuthQuery S) (ckSt : AuthM5CkState S) :
    ∀ x ∈ support (authM5CkCutStep S P idx chal? q ckSt),
      x.2.sendCount = if isAuthSendQuery (.inr q) then ckSt.sendCount + 1 else ckSt.sendCount := by
  unfold authM5CkCutStep
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    intro x hx; dsimp only at hx; simp only [isAuthSendQuery, ↓reduceIte]
    split at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    · simp only [MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨p?, _, hx⟩
      cases p? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      | some p =>
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, _, rfl⟩; rfl
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    intro x hx; dsimp only at hx; simp only [isAuthSendQuery, ↓reduceIte]
    split at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; rfl
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    intro x hx; simp only [isAuthSendQuery, ↓reduceIte]
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl

private theorem authM5CkCutStep_preserves_valid (S : Setup) (P : Primitives) (idx : Nat)
    (chal? : Option (Bytes × Bytes)) (q : AuthQuery S) (ckSt : AuthM5CkState S)
    (hV : ValidAuthM5 S P ckSt.mst) :
    ∀ x ∈ support (authM5CkCutStep S P idx chal? q ckSt), ValidAuthM5 S P x.2.mst := by
  unfold authM5CkCutStep
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split
    · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV
    · intro x hx
      simp only [MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨p?, hp?, hx⟩
      cases p? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV
      | some p =>
        obtain ⟨hSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed true false P _ u bundle m0 m1 ckSt.mst hp?
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨pair, _, rfl⟩
        unfold finishPreparedSendCkPure; dsimp only
        cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none => exact hV.withCaches _ _ _ _
        | some sp =>
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
          have hIs : IsSendSessionId S p.sid := by rw [hSid]; exact trivial
          have hNU : ckSt.mst.hyb.base.usedSendSessions.contains p.sid = false := by
            rw [hSid]; exact hNotUsed
          rw [finishAuthM5SendNoP_eq P]
          exact hV.finishSend p.sid hIs hNU p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
            p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon
            p.pqspkHon p.drKey p.rk1 p.ck1_0 pair.1 pair.2 spqrSalt? pqRatchetMsg _ _ _ p.msgPlain
            p.roCache' p.rootRoCache'
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    dsimp only
    split
    · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV
    · rename_i p hp
      obtain ⟨hTag, hVP⟩ := by
        first | exact prepareAuthM5RecvOPKPure_valid true P k j o msg ckSt.mst hV hp
              | exact prepareAuthM5RecvNoOPKPure_valid true P k j l msg ckSt.mst hV hp
      intro x hx
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨schedRes, _, rfl⟩
      rw [← hTag] at hVP
      exact authM5RecvTag_finishPure_preserves_valid true P p.tag schedRes hVP
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    dsimp only
    intro x hx
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact authM5Step_other_preserves_valid .g3_7_send true P _ ckSt.mst
      ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hV y hy

private theorem simulateQ_prfCkSendStepPrim (S : Setup) (P : Primitives) (idx : Nat)
    (mkSeedChal ck1_1Chal : Bytes) (q : AuthQuery S) (ckSt : AuthM5CkState S)
    (hV : ValidAuthM5 S P ckSt.mst) :
    let projCk : AuthM5CkState S → AuthM5CkState S :=
      fun s => { s with mst := cacheAuthAdvKeysM5 P s.mst }
    simulateQ (primBaseImpl P) (prfCkSendStepPrim S idx mkSeedChal ck1_1Chal q (projCk ckSt)) =
      Prod.map id projCk <$> authM5CkCutStep S P idx (some (mkSeedChal, ck1_1Chal)) q ckSt := by
  intro projCk
  have hV' : ValidAuthM5 S P (cacheAuthAdvKeysM5 P ckSt.mst) :=
    ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
  have hAdv : ValidAdvKeysPow8 P (cacheAuthAdvKeysM5 P ckSt.mst).hyb.base.advKeys :=
    validAdvKeysPow8_cacheAuthAdvKeysM5 P ckSt.mst
  have hFinCache : ∀ (p : PreparedAuthM5Send S) (ms cn : Bytes),
      finishPreparedSendCkPure P p ms cn (cacheAuthAdvKeysM5 P ckSt.mst) =
        Prod.map id (cacheAuthAdvKeysM5 P) (finishPreparedSendCkPure P p ms cn ckSt.mst) := by
    intro p ms cn
    unfold finishPreparedSendCkPure cacheAuthAdvKeysM5; dsimp only
    cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => rfl
    | some sp =>
      rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
      unfold finishAuthM5SendNoP; dsimp only
      cases p.peerPrincipal?.isSome <;> rfl
  have hRecvSim : ∀ (p : PreparedAuthM5Recv S),
      p.tag.hstDec = p.hstDec → ValidAuthM5 S P { hyb := p.hstDec } →
      p.matchedSess? = p.hstDec.idealSessions.find?
        (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr) →
      p.sameEph = (match p.matchedSess? with | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk | none => false) →
      p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk →
      p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg →
      let pC : PreparedAuthM5Recv S :=
        { p with
          hstDec := { p.hstDec with base := { p.hstDec.base with
            advKeys := p.hstDec.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
          tag := p.tag.mapHst (fun h => { h with base := { h.base with
            advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }) }
      simulateQ (primBaseImpl P) (do
          let schedRes ← evalAuthM5RecvScheduleG3_7Prim { cacheAuthAdvKeysM5 P ckSt.mst with hyb := pC.hstDec } pC
          let (resp, mst') ← pC.tag.finishPrim true schedRes
          return (resp, { ckSt with mst := mst' })) =
        Prod.map id projCk <$> (do
          let schedRes ← evalAuthM5RecvSchedule .g3_7_send P { ckSt.mst with hyb := p.hstDec }
            p.kEntry p.bEntry p.opkPk? p.secrets p.msg
          let r := p.tag.finishPure true P schedRes
          return (r.1, { ckSt with mst := r.2 })) := by
    intro p hTag hVP hM hE hD hA pC
    rw [simulateQ_bind, simulateQ_evalAuthM5RecvScheduleG3_7Prim P _ pC hM hE hD hA, map_bind]
    have hHstBase : pC.tag.hstDec.base =
        { p.hstDec.base with advKeys := p.hstDec.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } := by
      have hTagEq : pC.tag.hstDec = pC.hstDec := by
        cases hT : p.tag <;> (
          rw [hT] at hTag; dsimp only [AuthM5RecvTag.hstDec] at hTag
          simp only [pC, hT, AuthM5RecvTag.mapHst, AuthM5RecvTag.hstDec, hTag])
      exact congrArg AuthHybridState.base hTagEq
    refine bind_congr fun schedRes => ?_
    rw [simulateQ_bind, simulateQ_authM5RecvTag_finishPrim true P pC.tag schedRes
      (by rw [hHstBase]; exact hVP.principals_le) (by rw [hHstBase]; exact hVP.sentOPKEvents_le)
      (by rw [hHstBase]; exact hVP.sentNoOPKEvents_le), pure_bind, authM5RecvTag_finishPure_cache]
    simp [map_pure, projCk]
  unfold prfCkSendStepPrim authM5CkCutStep
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [projCk]; split
    · simp [map_pure]
    · rw [simulateQ_bind,
        simulateQ_prepareAuthM5SendPrim true false S P _ u bundle m0 m1 _ hV' hAdv,
        prepareAuthM5SendPure_cache, map_bind]
      refine bind_congr fun p? => ?_
      cases p? with
      | none => simp [map_pure]
      | some p =>
        dsimp only
        rw [simulateQ_bind, simulateQ_sampleCkSendPrim, map_bind]
        refine bind_congr fun pair => ?_
        rw [simulateQ_bind, simulateQ_finishPreparedSendCkPrim, pure_bind, hFinCache]
        simp [map_pure]
  | recvOPK k j o msg =>
    dsimp only [projCk]
    rw [simulateQ_bind, simulateQ_prepareAuthM5RecvOPKPrim true S P k j o msg _ hV' hAdv,
      pure_bind, prepareAuthM5RecvOPKPure_cache]
    cases hp : prepareAuthM5RecvOPKPure true P k j o msg ckSt.mst with
    | none => simp [map_pure]
    | some p =>
      obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvOPKPure_valid true P k j o msg ckSt.mst hV hp
      dsimp only [Option.map_some]
      have hF : p.matchedSess? = p.hstDec.idealSessions.find?
            (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr) ∧
          p.sameEph = (match p.matchedSess? with | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk | none => false) ∧
          p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk ∧
          p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg := by
        unfold prepareAuthM5RecvOPKPure at hp; dsimp only at hp
        repeat (split at hp; · cases hp)
        rcases h1 : ckSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with _ | ⟨_, kE⟩
        · rw [h1] at hp; cases hp
        rcases h2 : ckSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨_, bE⟩
        · rw [h1, h2] at hp; cases hp
        rcases h3 : ckSt.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with _ | ⟨_, oE⟩
        · rw [h1, h2, h3] at hp; cases hp
        rw [h1, h2, h3] at hp; dsimp only at hp
        split at hp; · cases hp
        split at hp; · cases hp
        cases hK : P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
        | none => rw [hK] at hp; cases hp
        | some ss => rw [hK] at hp; injection hp with hp'; subst hp'; exact ⟨rfl, rfl, rfl, rfl⟩
      exact hRecvSim p hTag hVP hF.1 hF.2.1 hF.2.2.1 hF.2.2.2
  | recvNoOPK k j l msg =>
    dsimp only [projCk]
    rw [simulateQ_bind, simulateQ_prepareAuthM5RecvNoOPKPrim true S P k j l msg _ hV' hAdv,
      pure_bind, prepareAuthM5RecvNoOPKPure_cache]
    cases hp : prepareAuthM5RecvNoOPKPure true P k j l msg ckSt.mst with
    | none => simp [map_pure]
    | some p =>
      obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid true P k j l msg ckSt.mst hV hp
      dsimp only [Option.map_some]
      have hF : p.matchedSess? = p.hstDec.idealSessions.find?
            (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr) ∧
          p.sameEph = (match p.matchedSess? with | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk | none => false) ∧
          p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk ∧
          p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg := by
        unfold prepareAuthM5RecvNoOPKPure at hp; dsimp only at hp
        repeat (split at hp; · cases hp)
        rcases h1 : ckSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with _ | ⟨_, kE⟩
        · rw [h1] at hp; cases hp
        rcases h2 : ckSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨_, bE⟩
        · rw [h1, h2] at hp; cases hp
        rw [h1, h2] at hp; dsimp only at hp
        split at hp; · cases hp
        cases hK : P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
        | none => rw [hK] at hp; cases hp
        | some ss => rw [hK] at hp; injection hp with hp'; subst hp'; exact ⟨rfl, rfl, rfl, rfl⟩
      exact hRecvSim p hTag hVP hF.1 hF.2.1 hF.2.2.1 hF.2.2.2
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    dsimp only [projCk]
    rw [simulateQ_bind,
      simulateQ_stepAuthM5OtherPrim true P .g3_7_send _ ckSt.mst
        ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩,
      bind_map_left, map_bind]
    refine bind_congr fun x => by simp [map_pure]

private theorem simulateQ_prfCkSendReduction_dist (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (mkSeedChal ck1_1Chal : Bytes) :
    simulateQ (primBaseImpl P) ((prfCkSendReductionAuth1Key S b A).dist mkSeedChal ck1_1Chal) =
      (sampleIndexRange S.N_send_tot >>= fun idx =>
        authM5CkCutExp S P idx (some (mkSeedChal, ck1_1Chal)) A.1) := by
  unfold prfCkSendReductionAuth1Key authM5CkCutExp; dsimp only
  rw [simulateQ_bind, simulateQ_embedUnif]
  refine bind_congr fun idx => ?_
  rw [simulateQ_bind, simulateQ_embedUnif]
  refine bind_congr fun secb => ?_
  rw [simulateQ_bind, simulateQ_runWithPrimStepM5]
  let projCk : AuthM5CkState S → AuthM5CkState S :=
    fun s => { s with mst := cacheAuthAdvKeysM5 P s.mst }
  have hProj := simulateQ_proj_inv_obs_m5 projCk (fun s => ValidAuthM5 S P s.mst)
    (authM5CkCutImpl S P idx (some (mkSeedChal, ck1_1Chal)))
    (fun gq => StateT.mk (fun s => simulateQ (primBaseImpl P) (prfCkSendStepPrim S idx mkSeedChal ck1_1Chal gq s)))
    (fun gq s hV => ⟨simulateQ_prfCkSendStepPrim S P idx mkSeedChal ck1_1Chal gq s hV,
      authM5CkCutStep_preserves_valid S P idx (some (mkSeedChal, ck1_1Chal)) gq s hV⟩)
    A.1.run (AuthM5CkState.empty S secb) (validAuthM5_empty S P secb)
    (fun res => finalizeAuthM5 S P true secb res.1 res.2.mst)
    (fun res => simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb res.1 res.2.mst))
    (fun res hV => by
      have hV' : ValidAuthM5 S P (cacheAuthAdvKeysM5 P res.2.mst) :=
        ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
      exact simulateQ_finalizeAuthM5Prim S P true secb res.1 (cacheAuthAdvKeysM5 P res.2.mst) hV')
  have hEmpty : projCk (AuthM5CkState.empty S secb) = AuthM5CkState.empty S secb := rfl
  rw [hEmpty] at hProj
  exact hProj

/-- Invariant for `.g3_6_send`: every stored `IdealAuthSession` has `mkSeed = P.chainKdfSeed ck1_0`
    and `ck1_1 = P.chainKdfNext ck1_0`. -/
private def IdealCkRealInv {S : Setup} (P : Primitives) (mst : AuthM5State S) : Prop :=
  ∀ s ∈ mst.hyb.idealSessions, s.mkSeed = P.chainKdfSeed s.ck1_0 ∧ s.ck1_1 = P.chainKdfNext s.ck1_0

private theorem authM5SendStep_eq_prep_ck (st : AuthM5Stage) {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ckSt : AuthM5CkState S) (hNotWon : (true && ckSt.mst.hyb.base.hasWonAuth) = false)
    (hFresh : st.idealFreshAead = false) (hRk : st.idealRkSend = true) (hMk : st.idealMkSend = false)
    (sampleCk : PreparedAuthM5Send S → ProbComp (Bytes × Bytes))
    (hSample : ∀ p, sampleCk p =
      if st.idealCkSend && p.isIdealSend then do let ms ← sampleBytes32; let cn ← sampleBytes32; pure (ms, cn)
      else pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)) :
    authM5SendStep st S P sid u bundle m0 m1 ckSt.mst =
      Prod.map id AuthM5CkState.mst <$> (do
        match ← prepareAuthM5SendPure true false P sid u bundle m0 m1 ckSt.mst with
        | none => return (.noneResp, { ckSt with sendCount := ckSt.sendCount + 1 })
        | some p =>
          let pair ← sampleCk p
          let r := finishPreparedSendCkPure P p pair.1 pair.2 ckSt.mst
          return (r.1, { mst := r.2, sendCount := ckSt.sendCount + 1 })) := by
  simp_rw [hSample]
  unfold authM5SendStep prepareAuthM5SendPure
  simp only [hNotWon, hFresh, hRk, hMk, Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false]
  cases (m0.length != m1.length)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases ckSt.mst.hyb.base.usedSendSessions.contains sid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases ckSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [map_pure]
      | some up =>
        rcases up with ⟨_, uEntry⟩; dsimp only
        cases (!(match findHonestPrincipal P ckSt.mst.hyb.base.principals bundle.ikB with
            | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases koskBundleOk P ckSt.mst.hyb.base.principals ckSt.mst.hyb.base.spkBundles
              ckSt.mst.hyb.base.opkEntries ckSt.mst.hyb.base.advKeys bundle
          · simp [map_pure]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [map_bind, bind_assoc]; refine bind_congr fun ekASk => ?_
            rw [bind_assoc]; refine bind_congr fun kemCoins => ?_
            rw [bind_assoc]; refine bind_congr fun ephASk => ?_
            rw [bind_assoc]; refine bind_congr fun spqrCoins => ?_
            cases (P.sigVerify (resolveSigPk P ckSt.mst.hyb.base.principals bundle.ikB)
                  (encodeEC bundle.spkB) bundle.spkSig &&
                P.sigVerify (resolveSigPk P ckSt.mst.hyb.base.principals bundle.ikB)
                  (encodeKEM bundle.pqspkB) bundle.pqspkSig)
            · simp [map_pure]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases P.kemEncaps bundle.pqspkB kemCoins with
              | none => simp [map_pure]
              | some km =>
                rcases km with ⟨ss, kemCt⟩; dsimp only
                cases ((match findHonestPrincipal P ckSt.mst.hyb.base.principals bundle.ikB with
                    | some (_, pEntry) => !pEntry.corrupted | none => false) ||
                  ((findHonestPrincipal P ckSt.mst.hyb.base.principals bundle.ikB).isSome &&
                    checkBundleSpkHonIdeal P ckSt.mst.hyb.base.principals ckSt.mst.hyb.base.spkBundles bundle &&
                    (checkBundleProvenanceExact P ckSt.mst.hyb.base.principals ckSt.mst.hyb.base.spkBundles
                      ckSt.mst.hyb.base.opkEntries bundle).2.2))
                · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte,
                    sampleSendDrKeyPure, sampleSendRkPure, bind_assoc, pure_bind]
                  refine bind_congr fun dkp => bind_congr fun rkp => ?_
                  simp only [map_pure]; unfold finishPreparedSendCkPure; dsimp only
                  cases P.spqrInitSend dkp.1.pqrKey spqrCoins with
                  | none => rfl
                  | some sp => rcases sp with ⟨_, _, _⟩; rfl
                · cases st.idealCkSend
                  · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, sampleSendDrKeyPure, sampleSendRkPure,
                        bind_assoc, pure_bind]
                    refine bind_congr fun dk => bind_congr fun r => bind_congr fun c => ?_
                    simp only [map_pure]; unfold finishPreparedSendCkPure; dsimp only
                    cases P.spqrInitSend dk.pqrKey spqrCoins with
                    | none => rfl
                    | some sp => rcases sp with ⟨_, _, _⟩; rfl
                  · simp only [Bool.and_self, ↓reduceIte, sampleSendDrKeyPure, sampleSendRkPure, map_bind, bind_assoc,
                        pure_bind]
                    refine bind_congr fun dk => bind_congr fun r => bind_congr fun c => bind_congr fun ms => bind_congr fun cn => ?_
                    simp only [map_pure]; unfold finishPreparedSendCkPure; dsimp only
                    cases P.spqrInitSend dk.pqrKey spqrCoins with
                    | none => rfl
                    | some sp => rcases sp with ⟨_, _, _⟩; rfl
        · simp [map_pure]
    · simp [map_pure]
  · simp [map_pure]

private theorem authM5Step_recvOPK_eq_prep (st : AuthM5Stage) {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg) (mst : AuthM5State S) :
    authM5Step st true S P (.recvOPK k j o msg) mst =
      match prepareAuthM5RecvOPKPure true P k j o msg mst with
      | none => pure (.noneResp, mst)
      | some p =>
        evalAuthM5RecvSchedule st P { mst with hyb := p.hstDec } p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun r =>
          pure (p.tag.finishPure true P r) := by
  unfold authM5Step prepareAuthM5RecvOPKPure
  cases hW : (true && mst.hyb.base.hasWonAuth)
  · simp only [hW, Bool.false_eq_true, ↓reduceIte]
    repeat (split; · rfl)
    cases mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rfl
    | some _ =>
      cases mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rfl
      | some pb =>
        cases mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => rfl
        | some _ =>
          dsimp only; split; · rfl
          split; · rfl
          cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt <;> rfl
  · simp only [hW, ↓reduceIte]

private theorem authM5Step_recvNoOPK_eq_prep (st : AuthM5Stage) {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg) (mst : AuthM5State S) :
    authM5Step st true S P (.recvNoOPK k j l msg) mst =
      match prepareAuthM5RecvNoOPKPure true P k j l msg mst with
      | none => pure (.noneResp, mst)
      | some p =>
        evalAuthM5RecvSchedule st P { mst with hyb := p.hstDec } p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun r =>
          pure (p.tag.finishPure true P r) := by
  unfold authM5Step prepareAuthM5RecvNoOPKPure
  cases hW : (true && mst.hyb.base.hasWonAuth)
  · simp only [hW, Bool.false_eq_true, ↓reduceIte]
    repeat (split; · rfl)
    cases mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rfl
    | some _ =>
      cases mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rfl
      | some pb =>
        dsimp only; split; · rfl
        cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt <;> rfl
  · simp only [hW, ↓reduceIte]

private theorem authM5CkCutExp_zero_eq_g3_6 (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    authM5CkCutExp S P 0 none A = authM5Exp .g3_6_send S P A := by
  unfold authM5CkCutExp authM5Exp authM5ExpWith
  refine bind_congr fun secb => ?_
  symm
  refine simulateQ_proj_inv_obs_m5 (fun s : AuthM5CkState S => s.mst)
    (fun s => IdealCkRealInv P s.mst)
    (authM5CkCutImpl S P 0 none) (pqxdhAuthM5Impl1Key .g3_6_send true S P)
    (fun gq ckSt hInv => ?_) A.run (AuthM5CkState.empty S secb)
    (fun _ h => by cases h)
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
    (fun x => finalizeAuthM5 S P true secb x.1 x.2)
    (fun _ _ => rfl)
  change (authM5Step .g3_6_send true S P gq ckSt.mst =
      Prod.map id AuthM5CkState.mst <$> authM5CkCutStep S P 0 none gq ckSt) ∧
    (∀ x ∈ support (authM5CkCutStep S P 0 none gq ckSt), IdealCkRealInv P x.2.mst)
  have hSampZero : ∀ (p : PreparedAuthM5Send S),
      sampleCkSendPure P 0 ckSt.sendCount none p =
        pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0) := by
    intro p; unfold sampleCkSendPure; simp only [Nat.not_lt_zero, ↓reduceIte, ite_self]
  have hSendInv : ∀ sid u bundle m0 m1,
      ∀ x ∈ support (do
          match ← prepareAuthM5SendPure true false P sid u bundle m0 m1 ckSt.mst with
          | none => return (AuthResponse.noneResp, { ckSt with sendCount := ckSt.sendCount + 1 })
          | some p =>
            let pair ← sampleCkSendPure P 0 ckSt.sendCount none p
            let r := finishPreparedSendCkPure P p pair.1 pair.2 ckSt.mst
            return (r.1, { mst := r.2, sendCount := ckSt.sendCount + 1 })),
        IdealCkRealInv P x.2.mst := by
    intro sid u bundle m0 m1 x hx
    simp_rw [hSampZero, pure_bind] at hx
    simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, _, hx⟩
    cases p? with
    | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hInv
    | some p =>
      simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
      unfold finishPreparedSendCkPure; dsimp only
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => exact hInv
      | some sp =>
        rcases sp with ⟨_, _, _⟩; dsimp only; unfold finishAuthM5SendNoP; dsimp only
        cases p.peerPrincipal?.isSome <;> cases p.isIdealSend <;> simp only [Bool.false_eq_true, ↓reduceIte]
        all_goals first | exact hInv | (intro s hs; rcases List.mem_cons.mp hs with rfl | hs'; exact ⟨rfl, rfl⟩; exact hInv s hs')
  have hRecvSchedEq : ∀ (mst : AuthM5State S) (kE : PrincipalEntry) (bE : SpkBundleEntry)
      (opk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg),
      IdealCkRealInv P mst →
      evalAuthM5RecvSchedule .g3_6_send P mst kE bE opk? secrets msg =
        evalAuthM5RecvSchedule .g3_7_send P mst kE bE opk? secrets msg := by
    intro mst kE bE opk? secrets msg hI
    unfold evalAuthM5RecvSchedule
    dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend, AuthM5Stage.forcedNone]
    cases hm : mst.hyb.idealSessions.find?
        (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opk? bE.pqspkPk msg.hdr) with
    | none => rfl
    | some s =>
      obtain ⟨hMk, hCk⟩ := hI s (List.mem_of_find?_eq_some hm)
      dsimp only; cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
      · rfl
      · simp only [↓reduceIte, pure_bind, hMk, hCk]; rfl
  have hRecvFinishInv : ∀ (p : PreparedAuthM5Recv S), p.tag.hstDec.idealSessions = ckSt.mst.hyb.idealSessions →
      ∀ (r : AuthM5RecvScheduleRes S), IdealCkRealInv P (p.tag.finishPure true P r).2 := by
    intro p hId ⟨res?, _, _, _, _⟩
    cases hT : p.tag <;>
      (rw [hT] at hId; dsimp only [AuthM5RecvTag.hstDec] at hId;
       unfold AuthM5RecvTag.finishPure finishAuthM5RecvOPK finishAuthM5RecvNoOPK; dsimp only;
       cases res? with
       | none => intro s hs; exact hInv s (hId ▸ hs)
       | some _ =>
         cases findHonestPrincipal P _ _ with
         | none => intro s hs; exact hInv s (hId ▸ hs)
         | some _ => dsimp only; split_ifs <;> (intro s hs; exact hInv s (hId ▸ hs)))
  have hPureNone : ∀ (s' : AuthM5CkState S), s'.mst = ckSt.mst →
      ((pure (AuthResponse.noneResp, ckSt.mst) : ProbComp _) =
        Prod.map id AuthM5CkState.mst <$> pure (AuthResponse.noneResp, s')) ∧
      (∀ x ∈ support (pure (AuthResponse.noneResp, s') : ProbComp _), IdealCkRealInv P x.2.mst) := by
    intro s' hM; exact ⟨by simp [map_pure, hM], fun x hx => by simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rw [hM]; exact hInv⟩
  cases hWon : (true && ckSt.mst.hyb.base.hasWonAuth)
  · cases gq with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      unfold authM5Step authM5CkCutStep; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
      split
      · exact hPureNone _ rfl
      · exact ⟨authM5SendStep_eq_prep_ck .g3_6_send P _ u bundle m0 m1 ckSt hWon rfl rfl rfl _
            (by intro p; simp [hSampZero, AuthM5Stage.idealCkSend]),
          hSendInv _ u bundle m0 m1⟩
    | recvOPK k j o msg | recvNoOPK k j l msg =>
      first | rw [authM5Step_recvOPK_eq_prep] | rw [authM5Step_recvNoOPK_eq_prep]
      unfold authM5CkCutStep; dsimp only
      split
      · exact hPureNone _ rfl
      · rename_i p hp
        have hId : p.hstDec.idealSessions = ckSt.mst.hyb.idealSessions ∧ p.tag.hstDec = p.hstDec := by
          first
          | (unfold prepareAuthM5RecvOPKPure at hp; dsimp only at hp
             iterate 4 (split at hp; · cases hp)
             rcases h1 : ckSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with _ | ⟨_, kE⟩
             · rw [h1] at hp; cases hp
             rcases h2 : ckSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨_, bE⟩
             · rw [h1, h2] at hp; cases hp
             rcases h3 : ckSt.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with _ | ⟨_, oE⟩
             · rw [h1, h2, h3] at hp; cases hp
             rw [h1, h2, h3] at hp; dsimp only at hp
             split at hp; · cases hp
             split at hp; · cases hp
             cases h4 : P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
             | none => rw [h4] at hp; cases hp
             | some _ => rw [h4] at hp; injection hp with hp'; subst hp'; exact ⟨rfl, rfl⟩)
          | (unfold prepareAuthM5RecvNoOPKPure at hp; dsimp only at hp
             iterate 4 (split at hp; · cases hp)
             rcases h1 : ckSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with _ | ⟨_, kE⟩
             · rw [h1] at hp; cases hp
             rcases h2 : ckSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨_, bE⟩
             · rw [h1, h2] at hp; cases hp
             rw [h1, h2] at hp; dsimp only at hp
             split at hp; · cases hp
             cases h4 : P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
             | none => rw [h4] at hp; cases hp
             | some _ => rw [h4] at hp; injection hp with hp'; subst hp'; exact ⟨rfl, rfl⟩)
        constructor
        · rw [map_bind, hRecvSchedEq { ckSt.mst with hyb := p.hstDec } _ _ _ _ _ (fun s hs => hInv s (hId.1 ▸ hs))]
          exact bind_congr fun r => by simp [map_pure]
        · intro x hx
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨r, _, rfl⟩
          exact hRecvFinishInv p (by rw [hId.2, hId.1]) r
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      unfold authM5CkCutStep
      refine ⟨by simp only [authM5Step, hWon, Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, Prod.map, id_eq, Prod.mk.eta, bind_pure], ?_⟩
      intro x hx
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨y, hy, rfl⟩
      unfold authM5Step at hy
      simp only [hWon, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
          Set.mem_singleton_iff] at hy
      rcases hy with ⟨_, _, rfl⟩; exact hInv
  · unfold authM5Step authM5CkCutStep
    cases gq with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      simp only [hWon, ↓reduceIte]; split
      · exact hPureNone _ rfl
      · unfold prepareAuthM5SendPure; simp only [hWon, ↓reduceIte, pure_bind]; exact hPureNone _ rfl
    | recvOPK _ _ _ _ => unfold prepareAuthM5RecvOPKPure; simp only [hWon, ↓reduceIte]; exact hPureNone _ rfl
    | recvNoOPK _ _ _ _ => unfold prepareAuthM5RecvNoOPKPure; simp only [hWon, ↓reduceIte]; exact hPureNone _ rfl
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      simp only [authM5Step, hWon, ↓reduceIte, pure_bind]; exact hPureNone _ rfl

private theorem authM5CkCutExp_end_eq_g3_7 (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    authM5CkCutExp S P S.N_send_tot none A.1 = authM5Exp .g3_7_send S P A.1 := by
  unfold authM5CkCutExp authM5Exp authM5ExpWith
  refine bind_congr fun secb => ?_
  symm
  refine simulateQ_proj_bound_obs_m5 isAuthSendQuery
    (fun s : AuthM5CkState S => s.mst)
    (fun k s => s.sendCount + k ≤ S.N_send_tot)
    (authM5CkCutImpl S P S.N_send_tot none)
    (pqxdhAuthM5Impl1Key .g3_7_send true S P)
    (fun hLe hI => by omega)
    (fun gq k ckSt hInv hPos => ?_)
    A.1.run S.N_send_tot A.2.2.1 (AuthM5CkState.empty S secb) (by simp [AuthM5CkState.empty])
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
    (fun x => finalizeAuthM5 S P true secb x.1 x.2)
    (fun _ _ _ => rfl)
  change (authM5Step .g3_7_send true S P gq ckSt.mst =
      Prod.map id AuthM5CkState.mst <$> authM5CkCutStep S P S.N_send_tot none gq ckSt) ∧
    (∀ x ∈ support (authM5CkCutStep S P S.N_send_tot none gq ckSt),
      x.2.sendCount + (if isAuthSendQuery (.inr gq) then k - 1 else k) ≤ S.N_send_tot)
  refine ⟨?_, fun x hx => by
    have hEq := authM5CkCutStep_sendCount_eq S P S.N_send_tot none gq ckSt x hx
    by_cases hs : isAuthSendQuery (.inr gq)
    · have := hPos hs; simp only [hs, ↓reduceIte] at hEq ⊢; omega
    · simp only [hs, ↓reduceIte] at hEq ⊢; omega⟩
  cases hWon : (true && ckSt.mst.hyb.base.hasWonAuth)
  · cases gq with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      have hLt : ckSt.sendCount < S.N_send_tot := by have := hPos trivial; omega
      unfold authM5Step authM5CkCutStep; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [map_pure]
      · exact authM5SendStep_eq_prep_ck .g3_7_send P _ u bundle m0 m1 ckSt hWon rfl rfl rfl _
          (fun p => by unfold sampleCkSendPure; simp only [hLt, AuthM5Stage.idealCkSend, Bool.true_and, ↓reduceIte])
    | recvOPK k j o msg | recvNoOPK k j l msg =>
      first | rw [authM5Step_recvOPK_eq_prep] | rw [authM5Step_recvNoOPK_eq_prep]
      unfold authM5CkCutStep; dsimp only
      split
      · simp [map_pure]
      · rw [map_bind]; exact bind_congr fun r => by simp [map_pure]
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      unfold authM5CkCutStep; rw [map_bind]
      conv_lhs => rw [← bind_pure (authM5Step .g3_7_send true S P _ ckSt.mst)]
      exact bind_congr fun _ => by simp [map_pure]
  · unfold authM5Step authM5CkCutStep
    cases gq with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      simp only [hWon, ↓reduceIte]; split
      · simp [map_pure]
      · unfold prepareAuthM5SendPure; simp only [hWon, ↓reduceIte, pure_bind, map_pure]; rfl
    | recvOPK _ _ _ _ => unfold prepareAuthM5RecvOPKPure; simp only [hWon, ↓reduceIte, map_pure]; rfl
    | recvNoOPK _ _ _ _ => unfold prepareAuthM5RecvNoOPKPure; simp only [hWon, ↓reduceIte, map_pure]; rfl
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      simp only [authM5Step, hWon, ↓reduceIte, pure_bind, map_pure]; rfl

private theorem evalAuthM5RecvSchedule_g3_7_clearIdealCk1_0 {S : Setup} (P : Primitives)
    (mst : AuthM5State S) (kE : PrincipalEntry) (bE : SpkBundleEntry)
    (opk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    evalAuthM5RecvSchedule .g3_7_send P (clearIdealCk1_0 mst) kE bE opk? secrets msg =
      evalAuthM5RecvSchedule .g3_7_send P mst kE bE opk? secrets msg := by
  unfold evalAuthM5RecvSchedule clearIdealCk1_0
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
    AuthM5Stage.forcedNone]
  have hFind : (mst.hyb.idealSessions.map (fun s => { s with ck1_0 := [] })).find?
      (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opk? bE.pqspkPk msg.hdr) =
      (mst.hyb.idealSessions.find?
        (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opk? bE.pqspkPk msg.hdr)).map
        (fun s => { s with ck1_0 := [] }) := by
    induction mst.hyb.idealSessions with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.map_cons, List.find?_cons]
      have hm : matchIdealAuthHandshake P kE.ikAPk bE.spkPk opk? bE.pqspkPk msg.hdr { s with ck1_0 := [] } =
          matchIdealAuthHandshake P kE.ikAPk bE.spkPk opk? bE.pqspkPk msg.hdr s := rfl
      rw [hm]
      cases matchIdealAuthHandshake P kE.ikAPk bE.spkPk opk? bE.pqspkPk msg.hdr s <;> simp [ih]
  rw [hFind]
  cases mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opk? bE.pqspkPk msg.hdr) with
  | none => rfl
  | some s => rfl

private theorem authM5CkCutExp_real_chal (S : Setup) (P : Primitives) (idx : Nat)
    (A : AuthAdversary S) :
    𝒟[do
        let ck ← sampleBytes32
        authM5CkCutExp S P idx (some (P.chainKdfSeed ck, P.chainKdfNext ck)) A] =
      𝒟[authM5CkCutExp S P idx none A] := by
  unfold authM5CkCutExp
  rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 ($ᵗ Bool)]
  apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool)
  intro secb _
  let proj : AuthM5CkState S → AuthM5CkState S := fun s => { s with mst := clearIdealCk1_0 s.mst }
  let stepClear : (chal? : Option (Bytes × Bytes)) → QueryImpl (authSpec S) (StateT (AuthM5CkState S) ProbComp) :=
    fun chal? q => StateT.mk (fun s => Prod.map id proj <$> authM5CkCutStep S P idx chal? q s)
  have hProjStep : ∀ (chal? : Option (Bytes × Bytes)) (q : AuthQuery S) (s : AuthM5CkState S),
      (stepClear chal? q).run (proj s) = Prod.map id proj <$> (authM5CkCutImpl S P idx chal? q).run s := by
    intro chal? q s
    change Prod.map id proj <$> authM5CkCutStep S P idx chal? q (proj s) =
      Prod.map id proj <$> authM5CkCutStep S P idx chal? q s
    unfold authM5CkCutStep
    cases q with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      dsimp only [proj]
      split; · simp [map_pure, clearIdealCk1_0_idem]
      change Prod.map id proj <$> (prepareAuthM5SendPure true false P _ u bundle m0 m1 s.mst >>= _) = _
      rw [map_bind, map_bind]; refine bind_congr fun p? => ?_
      cases p? with
      | none => simp [map_pure, proj, clearIdealCk1_0_idem]
      | some p =>
        dsimp only; rw [map_bind, map_bind]; refine bind_congr fun pair => ?_
        simp only [map_pure, Prod.map, id_eq, proj]
        unfold finishPreparedSendCkPure; dsimp only
        cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none => simp [clearIdealCk1_0, List.map_map, Function.comp_def]
        | some sp =>
          rcases sp with ⟨_, _, _⟩; dsimp only
          unfold finishAuthM5SendNoP; dsimp only
          cases p.peerPrincipal?.isSome <;> cases p.isIdealSend <;>
            simp [clearIdealCk1_0, List.map_map, Function.comp_def]
    | recvOPK k j o msg | recvNoOPK k j l msg =>
      dsimp only [proj]
      have hFindClear : ∀ (pred : IdealAuthSession S → Bool)
          (hPred : ∀ x, pred { x with ck1_0 := [] } = pred x) (ls : List (IdealAuthSession S)),
          (ls.map (fun x => { x with ck1_0 := [] })).find? pred =
            (ls.find? pred).map (fun x => { x with ck1_0 := [] }) := by
        intro pred hPred ls
        induction ls with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons, List.find?_cons, hPred]; cases pred x <;> simp [ih]
      let clrP : PreparedAuthM5Recv S → PreparedAuthM5Recv S := fun p =>
        { p with
          matchedSess? := p.matchedSess?.map (fun x => { x with ck1_0 := [] })
          hstDec := { p.hstDec with idealSessions := p.hstDec.idealSessions.map (fun x => { x with ck1_0 := [] }) }
          tag := p.tag.mapHst (fun h => { h with idealSessions := h.idealSessions.map (fun x => { x with ck1_0 := [] }) }) }
      have hRecvClear : ∀ (prep : Option (PreparedAuthM5Recv S)),
          Prod.map id proj <$> (match prep.map clrP with
            | none => return (AuthResponse.noneResp, { s with mst := clearIdealCk1_0 s.mst })
            | some p => do
              let schedRes ← evalAuthM5RecvSchedule .g3_7_send P { clearIdealCk1_0 s.mst with hyb := p.hstDec }
                p.kEntry p.bEntry p.opkPk? p.secrets p.msg
              let r := p.tag.finishPure true P schedRes
              return (r.1, { s with mst := r.2 })) =
          Prod.map id proj <$> (match prep with
            | none => return (AuthResponse.noneResp, s)
            | some p => do
              let schedRes ← evalAuthM5RecvSchedule .g3_7_send P { s.mst with hyb := p.hstDec }
                p.kEntry p.bEntry p.opkPk? p.secrets p.msg
              let r := p.tag.finishPure true P schedRes
              return (r.1, { s with mst := r.2 })) := by
        intro prep; cases prep with
        | none => simp [map_pure, proj, clearIdealCk1_0_idem]
        | some p =>
          dsimp only [Option.map_some, clrP]
          have hClrEq : { clearIdealCk1_0 s.mst with
              hyb := { p.hstDec with idealSessions := p.hstDec.idealSessions.map (fun x => { x with ck1_0 := [] }) } } =
              clearIdealCk1_0 { s.mst with hyb := p.hstDec } := rfl
          rw [map_bind, map_bind, hClrEq,
            evalAuthM5RecvSchedule_g3_7_clearIdealCk1_0 P { s.mst with hyb := p.hstDec }
              p.kEntry p.bEntry p.opkPk? p.secrets p.msg]
          refine bind_congr fun ⟨res?, _, _, _, _⟩ => ?_
          simp only [map_pure, Prod.map, id_eq, proj]
          cases p.tag <;> (
            unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvOPK finishAuthM5RecvNoOPK clearIdealCk1_0
            dsimp only
            cases res? with
            | none => simp [List.map_map, Function.comp_def]
            | some val =>
              rcases val with ⟨_, _, _, _⟩; dsimp only
              cases findHonestPrincipal P _ _ with
              | none => simp [List.map_map, Function.comp_def]
              | some _ => dsimp only; split_ifs <;> simp [List.map_map, Function.comp_def])
      have hPrep : ∀ p?, (match p? with
          | Sum.inl (k, j, o) => prepareAuthM5RecvOPKPure true P k j o msg (clearIdealCk1_0 s.mst) =
              Option.map clrP (prepareAuthM5RecvOPKPure true P k j o msg s.mst)
          | Sum.inr (k, j, l) => prepareAuthM5RecvNoOPKPure true P k j l msg (clearIdealCk1_0 s.mst) =
              Option.map clrP (prepareAuthM5RecvNoOPKPure true P k j l msg s.mst)) := by
        intro p?; rcases p? with ⟨k, j, o⟩ | ⟨k, j, l⟩
        · unfold prepareAuthM5RecvOPKPure clearIdealCk1_0; dsimp only
          iterate 4 (split; · rfl)
          cases s.mst.hyb.base.principals.find? _ with | none => rfl | some _ =>
          cases s.mst.hyb.base.spkBundles.find? _ with | none => rfl | some pb =>
          cases s.mst.hyb.base.opkEntries.find? _ with | none => rfl | some po =>
          dsimp only
          by_cases hC : po.2.consumed = true
          · simp only [hC, ↓reduceIte, Option.map_none]
          simp only [hC, Bool.false_eq_true, ↓reduceIte]
          by_cases hR : (!(checkAndMarkKyberBaseKeySeen s.mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
              !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
          · simp only [hR, ↓reduceIte, Option.map_none]
          simp only [hR, Bool.false_eq_true, ↓reduceIte]
          cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with | none => rfl | some _ =>
          dsimp only; rw [hFindClear _ (fun _ => rfl) s.mst.hyb.idealSessions]
          cases s.mst.hyb.idealSessions.find? _ <;> simp only [Option.map_none, Option.map_some, clrP,
              AuthM5RecvTag.mapHst]
        · unfold prepareAuthM5RecvNoOPKPure clearIdealCk1_0; dsimp only
          iterate 4 (split; · rfl)
          cases s.mst.hyb.base.principals.find? _ with | none => rfl | some _ =>
          cases s.mst.hyb.base.spkBundles.find? _ with | none => rfl | some pb =>
          dsimp only
          by_cases hR : (!(checkAndMarkKyberBaseKeySeen s.mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
              !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
          · simp only [hR, ↓reduceIte, Option.map_none]
          simp only [hR, Bool.false_eq_true, ↓reduceIte]
          cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with | none => rfl | some _ =>
          dsimp only; rw [hFindClear _ (fun _ => rfl) s.mst.hyb.idealSessions]
          cases s.mst.hyb.idealSessions.find? _ <;> simp only [Option.map_none, Option.map_some, clrP,
              AuthM5RecvTag.mapHst]
      first | rw [hPrep (.inl (k, j, o))] | rw [hPrep (.inr (k, j, l))]
      exact hRecvClear _
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      dsimp only [proj]; unfold authM5Step; dsimp only [clearIdealCk1_0]
      split
      · simp [map_pure, List.map_map, Function.comp_def]
      · simp only [map_bind, bind_assoc, pure_bind, map_pure, Prod.map, id_eq,
          List.map_map, Function.comp_def]
  have hUseClear : ∀ (chal? : Option (Bytes × Bytes)),
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CkState S) ProbComp) +
        stepClear chal?) A.run).run (AuthM5CkState.empty S secb) >>=
        fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) =
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CkState S) ProbComp) +
        authM5CkCutImpl S P idx chal?) A.run).run (AuthM5CkState.empty S secb) >>=
        fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) := fun chal? =>
    simulateQ_proj_inv_obs_m5 proj (fun _ => True)
      (authM5CkCutImpl S P idx chal?) (stepClear chal?)
      (fun gq s _ => ⟨hProjStep chal? gq s, fun _ _ => trivial⟩)
      A.run (AuthM5CkState.empty S secb) trivial
      (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
      (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
      (fun _ _ => rfl)
  rw [← hUseClear none]
  have hL : (sampleBytes32 >>= fun ck =>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CkState S) ProbComp) +
        authM5CkCutImpl S P idx (some (P.chainKdfSeed ck, P.chainKdfNext ck))) A.run).run
        (AuthM5CkState.empty S secb) >>= fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) =
      (sampleBytes32 >>= fun ck =>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CkState S) ProbComp) +
        stepClear (some (P.chainKdfSeed ck, P.chainKdfNext ck))) A.run).run
        (AuthM5CkState.empty S secb) >>= fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) := by
    congr 1; funext ck; exact (hUseClear (some (P.chainKdfSeed ck, P.chainKdfNext ck))).symm
  rw [hL]
  have hStepSendDist : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
      (m0 m1 : Bytes) (s : AuthM5CkState S) (cont : AuthResponse × AuthM5CkState S → ProbComp Bool),
      s.sendCount = idx →
      𝒟[sampleBytes32 >>= fun ck =>
          (Prod.map id proj <$> (do
            match ← prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst with
            | none => return (.noneResp, { s with sendCount := s.sendCount + 1 })
            | some p =>
              let pair ← sampleCkSendPure P idx s.sendCount (some (P.chainKdfSeed ck, P.chainKdfNext ck)) p
              let r := finishPreparedSendCkPure P p pair.1 pair.2 s.mst
              return (r.1, { mst := r.2, sendCount := s.sendCount + 1 }))) >>= cont] =
      𝒟[(Prod.map id proj <$> (do
            match ← prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst with
            | none => return (.noneResp, { s with sendCount := s.sendCount + 1 })
            | some p =>
              let pair ← sampleCkSendPure P idx s.sendCount none p
              let r := finishPreparedSendCkPure P p pair.1 pair.2 s.mst
              return (r.1, { mst := r.2, sendCount := s.sendCount + 1 }))) >>= cont] := by
    intro sid u bundle m0 m1 s cont hIdx
    subst hIdx
    have hSimpE : ∀ ck (p : PreparedAuthM5Send S),
        sampleCkSendPure P s.sendCount s.sendCount (some (P.chainKdfSeed ck, P.chainKdfNext ck)) p =
          pure (if p.isIdealSend then (P.chainKdfSeed ck, P.chainKdfNext ck)
                else (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)) := by
      intro ck p; unfold sampleCkSendPure; cases p.isIdealSend <;> simp
    have hSimpL : ∀ (p : PreparedAuthM5Send S),
        sampleCkSendPure P s.sendCount s.sendCount none p =
          pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0) := by
      intro p; unfold sampleCkSendPure; cases p.isIdealSend <;> simp
    simp_rw [hSimpE, hSimpL, pure_bind, bind_map_left, bind_assoc]
    unfold prepareAuthM5SendPure; dsimp only
    cases (true && s.mst.hyb.base.hasWonAuth)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (m0.length != m1.length)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases s.mst.hyb.base.usedSendSessions.contains sid
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases s.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none => simp only [pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
          | some up =>
            rcases up with ⟨_, uEntry⟩; dsimp only
            cases (!(match findHonestPrincipal P s.mst.hyb.base.principals bundle.ikB with
                | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases koskBundleOk P s.mst.hyb.base.principals s.mst.hyb.base.spkBundles
                  s.mst.hyb.base.opkEntries s.mst.hyb.base.advKeys bundle
              · simp only [Bool.not_false, ↓reduceIte, pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleScalar32]
                apply OracleComp.evalDist_bind_congr_of_support; intro ekASk _
                rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleCoins32]
                apply OracleComp.evalDist_bind_congr_of_support; intro kemCoins _
                rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleScalar32]
                apply OracleComp.evalDist_bind_congr_of_support; intro ephASk _
                rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleCoins32]
                apply OracleComp.evalDist_bind_congr_of_support; intro spqrCoins _
                cases (P.sigVerify (resolveSigPk P s.mst.hyb.base.principals bundle.ikB)
                      (encodeEC bundle.spkB) bundle.spkSig &&
                    P.sigVerify (resolveSigPk P s.mst.hyb.base.principals bundle.ikB)
                      (encodeKEM bundle.pqspkB) bundle.pqspkSig)
                · simp only [Bool.not_false, ↓reduceIte, pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases P.kemEncaps bundle.pqspkB kemCoins with
                  | none => simp only [pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
                  | some km =>
                    rcases km with ⟨ss, kemCt⟩; dsimp only
                    cases hIdeal : ((match findHonestPrincipal P s.mst.hyb.base.principals bundle.ikB with
                        | some (_, pEntry) => !pEntry.corrupted | none => false) ||
                      ((findHonestPrincipal P s.mst.hyb.base.principals bundle.ikB).isSome &&
                        checkBundleSpkHonIdeal P s.mst.hyb.base.principals s.mst.hyb.base.spkBundles bundle &&
                        (checkBundleProvenanceExact P s.mst.hyb.base.principals s.mst.hyb.base.spkBundles
                          s.mst.hyb.base.opkEntries bundle).2.2))
                    · simp only [Bool.false_eq_true, ↓reduceIte, sampleSendDrKeyPure, sampleSendRkPure, bind_assoc, pure_bind]
                      exact OracleComp.evalDist_bind_const sampleBytes32 _
                    · simp only [↓reduceIte, sampleSendDrKeyPure, sampleSendRkPure, bind_assoc, pure_bind]
                      rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleDRKey96]
                      apply OracleComp.evalDist_bind_congr_of_support; intro dk _
                      rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleBytes32]
                      apply OracleComp.evalDist_bind_congr_of_support; intro rk1 _
                      let mkPrep : Bytes → PreparedAuthM5Send S := fun c0 =>
                        { sid := sid, uEntry := uEntry,
                          peerPrincipal? := findHonestPrincipal P s.mst.hyb.base.principals bundle.ikB,
                          isFreshPeer := match findHonestPrincipal P s.mst.hyb.base.principals bundle.ikB with
                            | some (_, pEntry) => !pEntry.corrupted | none => false,
                          isIdealSend := true, bundle := bundle, m0 := m0, m1 := m1,
                          ekASk := ekASk, ekAPk := P.x25519Base ekASk, ss := ss, kemCt := kemCt,
                          ephASk := ephASk, ephAPk := P.x25519Base ephASk, spqrCoins := spqrCoins,
                          spkHon := (checkBundleProvenanceExact P s.mst.hyb.base.principals s.mst.hyb.base.spkBundles s.mst.hyb.base.opkEntries bundle).1,
                          opkHon := (checkBundleProvenanceExact P s.mst.hyb.base.principals s.mst.hyb.base.spkBundles s.mst.hyb.base.opkEntries bundle).2.1,
                          pqspkHon := (checkBundleProvenanceExact P s.mst.hyb.base.principals s.mst.hyb.base.spkBundles s.mst.hyb.base.opkEntries bundle).2.2,
                          drKey := dk, rk1 := rk1, ck1_0 := c0,
                          msgPlain := if (match findHonestPrincipal P s.mst.hyb.base.principals bundle.ikB with
                              | some (_, pEntry) => !pEntry.corrupted | none => false)
                            then (if s.mst.hyb.base.secb then m1 else m0) else m0,
                          roCache' := s.mst.hyb.base.roCache, rootRoCache' := s.mst.hyb.base.rootRoCache }
                      have hIndep : ∀ ck c0 : Bytes,
                          Prod.map id proj ((finishPreparedSendCkPure P (mkPrep c0)
                              (P.chainKdfSeed ck) (P.chainKdfNext ck) s.mst).1,
                            { mst := (finishPreparedSendCkPure P (mkPrep c0)
                                (P.chainKdfSeed ck) (P.chainKdfNext ck) s.mst).2,
                              sendCount := s.sendCount + 1 }) =
                          Prod.map id proj ((finishPreparedSendCkPure P (mkPrep ck)
                              (P.chainKdfSeed ck) (P.chainKdfNext ck) s.mst).1,
                            { mst := (finishPreparedSendCkPure P (mkPrep ck)
                                (P.chainKdfSeed ck) (P.chainKdfNext ck) s.mst).2,
                              sendCount := s.sendCount + 1 }) := by
                        intro ck c0
                        unfold finishPreparedSendCkPure proj clearIdealCk1_0; dsimp only [mkPrep]
                        cases P.spqrInitSend dk.pqrKey spqrCoins with
                        | none => rfl
                        | some sp =>
                          rcases sp with ⟨_, _, _⟩; dsimp only
                          unfold finishAuthM5SendNoP; dsimp only
                          cases (findHonestPrincipal P s.mst.hyb.base.principals bundle.ikB).isSome <;> rfl
                      apply OracleComp.evalDist_bind_congr_of_support sampleBytes32; intro ck _
                      change 𝒟[sampleBytes32 >>= fun c0 =>
                          cont (Prod.map id proj ((finishPreparedSendCkPure P (mkPrep c0)
                              (P.chainKdfSeed ck) (P.chainKdfNext ck) s.mst).1,
                            { mst := (finishPreparedSendCkPure P (mkPrep c0)
                                (P.chainKdfSeed ck) (P.chainKdfNext ck) s.mst).2,
                              sendCount := s.sendCount + 1 }))] =
                        𝒟[cont (Prod.map id proj ((finishPreparedSendCkPure P (mkPrep ck)
                            (P.chainKdfSeed ck) (P.chainKdfNext ck) s.mst).1,
                          { mst := (finishPreparedSendCkPure P (mkPrep ck)
                              (P.chainKdfSeed ck) (P.chainKdfNext ck) s.mst).2,
                            sendCount := s.sendCount + 1 }))]
                      simp_rw [hIndep ck]
                      exact OracleComp.evalDist_bind_const sampleBytes32 _
            · simp only [↓reduceIte, pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
        · simp only [↓reduceIte, pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
      · simp only [↓reduceIte, pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
    · simp only [↓reduceIte, pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
  refine (evalDist_defer_once_m5 sampleBytes32 (fun s : AuthM5CkState S => decide (idx < s.sendCount))
    (fun _ => True)
    (fun ck => stepClear (some (P.chainKdfSeed ck, P.chainKdfNext ck)))
    (stepClear none) ?_ ?_ A.run (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)).2
    (AuthM5CkState.empty S secb) trivial (by simp [AuthM5CkState.empty])
  · intro ck gq s _ hUsed
    have hGt : idx < s.sendCount := decide_eq_true_eq.mp hUsed
    have hNe : (s.sendCount == idx) = false := beq_false_of_ne (by omega)
    constructor
    · change Prod.map id proj <$> authM5CkCutStep S P idx (some (P.chainKdfSeed ck, P.chainKdfNext ck)) gq s =
        Prod.map id proj <$> authM5CkCutStep S P idx none gq s
      cases gq with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        unfold authM5CkCutStep sampleCkSendPure
        simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
      | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
    · intro x hx
      refine ⟨trivial, decide_eq_true_eq.mpr ?_⟩
      change x ∈ support (Prod.map id proj <$> authM5CkCutStep S P idx none gq s) at hx
      rw [support_map] at hx; rcases hx with ⟨y, hy, rfl⟩
      have hCnt := authM5CkCutStep_sendCount_eq S P idx none gq s y hy
      dsimp only [proj, Prod.map, id_eq]; split at hCnt <;> omega
  · intro gq s _ hUnused
    have hLe : s.sendCount ≤ idx := Nat.not_lt.mp (of_decide_eq_false hUnused)
    by_cases hSend : isAuthSendQuery (.inr gq)
    · by_cases hEq : s.sendCount = idx
      · right
        have hSuppAny : ∀ chal?, ∀ x ∈ support ((stepClear chal? gq).run s),
            True ∧ decide (idx < x.2.sendCount) = true := by
          intro chal? x hx
          refine ⟨trivial, decide_eq_true_eq.mpr ?_⟩
          change x ∈ support (Prod.map id proj <$> authM5CkCutStep S P idx chal? gq s) at hx
          rw [support_map] at hx; rcases hx with ⟨y, hy, rfl⟩
          have hCnt := authM5CkCutStep_sendCount_eq S P idx chal? gq s y hy
          simp only [hSend, ↓reduceIte] at hCnt; dsimp only [proj, Prod.map, id_eq]; omega
        refine ⟨fun cont => ?_, fun ck => hSuppAny _, hSuppAny none⟩
        cases gq with
        | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
          change 𝒟[sampleBytes32 >>= fun ck =>
              (Prod.map id proj <$> authM5CkCutStep S P idx
                (some (P.chainKdfSeed ck, P.chainKdfNext ck)) _ s) >>= cont] =
            𝒟[(Prod.map id proj <$> authM5CkCutStep S P idx none _ s) >>= cont]
          unfold authM5CkCutStep; dsimp only
          split
          · simp only [map_pure, pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
          · exact hStepSendDist _ u bundle m0 m1 s cont hEq
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
        | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          exact False.elim hSend
      · left
        have hLt : s.sendCount < idx := by omega
        refine ⟨fun ck => ?_, fun x hx => ⟨trivial, decide_eq_false (by
          change x ∈ support (Prod.map id proj <$> authM5CkCutStep S P idx none gq s) at hx
          rw [support_map] at hx; rcases hx with ⟨y, hy, rfl⟩
          have hCnt := authM5CkCutStep_sendCount_eq S P idx none gq s y hy
          simp only [hSend, ↓reduceIte] at hCnt; dsimp only [proj, Prod.map, id_eq]; omega)⟩⟩
        change Prod.map id proj <$> authM5CkCutStep S P idx (some (P.chainKdfSeed ck, P.chainKdfNext ck)) gq s =
          Prod.map id proj <$> authM5CkCutStep S P idx none gq s
        cases gq with
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
          unfold authM5CkCutStep sampleCkSendPure; simp only [hLt, ↓reduceIte]
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
        | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
    · left
      refine ⟨fun ck => ?_, fun x hx => ⟨trivial, decide_eq_false (by
        change x ∈ support (Prod.map id proj <$> authM5CkCutStep S P idx none gq s) at hx
        rw [support_map] at hx; rcases hx with ⟨y, hy, rfl⟩
        have hCnt := authM5CkCutStep_sendCount_eq S P idx none gq s y hy
        simp only [hSend, ↓reduceIte] at hCnt; dsimp only [proj, Prod.map, id_eq]; omega)⟩⟩
      cases gq with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hSend trivial)
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
      | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl

private theorem authM5CkCutExp_ideal_chal (S : Setup) (P : Primitives) (idx : Nat)
    (A : AuthAdversary S) :
    𝒟[do
        let r1 ← sampleBytes32
        let r2 ← sampleBytes32
        authM5CkCutExp S P idx (some (r1, r2)) A] =
      𝒟[authM5CkCutExp S P (idx + 1) none A] := by
  unfold authM5CkCutExp
  let D : ProbComp (Bytes × Bytes) := do
    let r1 ← sampleBytes32
    let r2 ← sampleBytes32
    pure (r1, r2)
  have hD : (do
      let r1 ← sampleBytes32
      let r2 ← sampleBytes32
      let secb ← $ᵗ Bool
      let fullImpl :=
        (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CkState S) ProbComp) +
        authM5CkCutImpl S P idx (some (r1, r2))
      let (b', finalSt) ← (simulateQ fullImpl A.run).run (AuthM5CkState.empty S secb)
      finalizeAuthM5 S P true secb b' finalSt.mst) =
    (D >>= fun pair => do
      let secb ← $ᵗ Bool
      let fullImpl :=
        (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CkState S) ProbComp) +
        authM5CkCutImpl S P idx (some pair)
      let (b', finalSt) ← (simulateQ fullImpl A.run).run (AuthM5CkState.empty S secb)
      finalizeAuthM5 S P true secb b' finalSt.mst) := by
    simp only [D, bind_assoc, pure_bind]
  rw [hD, OracleComp.evalDist_bind_bind_swap D ($ᵗ Bool)]
  apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool)
  intro secb _
  have hStepSendDist : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
      (m0 m1 : Bytes) (s : AuthM5CkState S) (cont : AuthResponse × AuthM5CkState S → ProbComp Bool),
      s.sendCount = idx →
      𝒟[D >>= fun pair =>
          (do
            match ← prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst with
            | none => return (.noneResp, { s with sendCount := s.sendCount + 1 })
            | some p =>
              let pr ← sampleCkSendPure P idx s.sendCount (some pair) p
              let r := finishPreparedSendCkPure P p pr.1 pr.2 s.mst
              return (r.1, { mst := r.2, sendCount := s.sendCount + 1 })) >>= cont] =
      𝒟[(do
            match ← prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst with
            | none => return (.noneResp, { s with sendCount := s.sendCount + 1 })
            | some p =>
              let pr ← sampleCkSendPure P (idx + 1) s.sendCount none p
              let r := finishPreparedSendCkPure P p pr.1 pr.2 s.mst
              return (r.1, { mst := r.2, sendCount := s.sendCount + 1 })) >>= cont] := by
    intro sid u bundle m0 m1 s cont hIdx
    subst hIdx
    simp only [bind_assoc]
    rw [OracleComp.evalDist_bind_bind_swap D (prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst)]
    apply OracleComp.evalDist_bind_congr_of_support; intro p? _
    cases p? with
    | none => simp only [pure_bind]; exact OracleComp.evalDist_bind_const D _
    | some p =>
      unfold sampleCkSendPure
      simp only [Nat.lt_irrefl, Nat.lt_succ_self, beq_self_eq_true, ↓reduceIte]
      cases p.isIdealSend
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact OracleComp.evalDist_bind_const D _
      · simp only [↓reduceIte, pure_bind, D, bind_assoc]
  refine (evalDist_defer_once_m5 D (fun s : AuthM5CkState S => decide (idx < s.sendCount))
    (fun _ => True)
    (fun pair => authM5CkCutImpl S P idx (some pair))
    (authM5CkCutImpl S P (idx + 1) none) ?_ ?_ A.run
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)).2
    (AuthM5CkState.empty S secb) trivial (by simp [AuthM5CkState.empty])
  · intro pair gq s _ hUsed
    have hGt : idx < s.sendCount := decide_eq_true_eq.mp hUsed
    have hNotLt1 : ¬ s.sendCount < idx := by omega
    have hNotLt2 : ¬ s.sendCount < idx + 1 := by omega
    have hNe1 : (s.sendCount == idx) = false := beq_false_of_ne (by omega)
    constructor
    · change authM5CkCutStep S P idx (some pair) gq s = authM5CkCutStep S P (idx + 1) none gq s
      cases gq with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        unfold authM5CkCutStep sampleCkSendPure
        simp only [hNotLt1, hNotLt2, hNe1, Bool.false_eq_true, ↓reduceIte, ite_self]
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
      | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
    · intro x hx
      refine ⟨trivial, decide_eq_true_eq.mpr ?_⟩
      have hCnt := authM5CkCutStep_sendCount_eq S P (idx + 1) none gq s x hx
      split at hCnt <;> omega
  · intro gq s _ hUnused
    have hLe : s.sendCount ≤ idx := Nat.not_lt.mp (of_decide_eq_false hUnused)
    by_cases hSend : isAuthSendQuery (.inr gq)
    · by_cases hEq : s.sendCount = idx
      · right
        have hSuppAny : ∀ i' chal?, ∀ x ∈ support (authM5CkCutStep S P i' chal? gq s),
            True ∧ decide (idx < x.2.sendCount) = true := by
          intro i' chal? x hx
          refine ⟨trivial, decide_eq_true_eq.mpr ?_⟩
          have hCnt := authM5CkCutStep_sendCount_eq S P i' chal? gq s x hx
          simp only [hSend, ↓reduceIte] at hCnt; omega
        refine ⟨fun cont => ?_, fun pair => hSuppAny idx (some pair), hSuppAny (idx + 1) none⟩
        cases gq with
        | sendOPK u i bundle m0 m1 =>
          change 𝒟[D >>= fun pair => authM5CkCutStep S P idx (some pair) (.sendOPK u i bundle m0 m1) s >>= cont] =
            𝒟[authM5CkCutStep S P (idx + 1) none (.sendOPK u i bundle m0 m1) s >>= cont]
          unfold authM5CkCutStep; dsimp only
          split
          · simp only [pure_bind]; exact OracleComp.evalDist_bind_const D _
          · exact hStepSendDist (.sendOPK u i) u bundle m0 m1 s cont hEq
        | sendNoOPK u i bundle m0 m1 =>
          change 𝒟[D >>= fun pair => authM5CkCutStep S P idx (some pair) (.sendNoOPK u i bundle m0 m1) s >>= cont] =
            𝒟[authM5CkCutStep S P (idx + 1) none (.sendNoOPK u i bundle m0 m1) s >>= cont]
          unfold authM5CkCutStep; dsimp only
          split
          · simp only [pure_bind]; exact OracleComp.evalDist_bind_const D _
          · exact hStepSendDist (.sendNoOPK u i) u bundle m0 m1 s cont hEq
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
        | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          exact False.elim hSend
      · left
        have hLt1 : s.sendCount < idx := by omega
        have hLt2 : s.sendCount < idx + 1 := by omega
        refine ⟨fun pair => ?_, fun x hx => ⟨trivial, decide_eq_false (by
          have hCnt := authM5CkCutStep_sendCount_eq S P (idx + 1) none gq s x hx
          simp only [hSend, ↓reduceIte] at hCnt; omega)⟩⟩
        change authM5CkCutStep S P idx (some pair) gq s = authM5CkCutStep S P (idx + 1) none gq s
        cases gq with
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
          unfold authM5CkCutStep sampleCkSendPure; simp only [hLt1, hLt2, ↓reduceIte]
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
        | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
    · left
      refine ⟨fun _ => ?_, fun x hx => ⟨trivial, decide_eq_false (by
        have hCnt := authM5CkCutStep_sendCount_eq S P (idx + 1) none gq s x hx
        simp only [hSend, ↓reduceIte] at hCnt; omega)⟩⟩
      cases gq with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hSend trivial)
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
      | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl

/-- **Hop `G3.6_send → G3.7_send` (`PrfChainKey` on ideal sends).** -/
theorem authM5_hop_G3_6_G3_7_le (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    |authM5Adv .g3_6_send S P A.1 - authM5Adv .g3_7_send S P A.1| ≤
      2 * (S.N_send_tot : ℝ) * (PrfChainKey P (prfCkSendReductionAuth1Key S b A)).toReal := by
  unfold authM5Adv
  rw [← authM5CkCutExp_zero_eq_g3_6 S P A.1, ← authM5CkCutExp_end_eq_g3_7 S P b A]
  by_cases hN : S.N_send_tot = 0
  · simp [hN]
  · have hPos : 0 < S.N_send_tot := Nat.pos_of_ne_zero hN
    refine abs_sub_boolBias_le_two_mul_of_avg_diff S.N_send_tot
      (fun i => authM5CkCutExp S P i none A.1) _ ?_
    let fBranch : Bool → ProbComp Bool := fun bit =>
      if bit then do
        let ck ← sampleBytes32
        let idx ← sampleIndexRange S.N_send_tot
        authM5CkCutExp S P idx (some (P.chainKdfSeed ck, P.chainKdfNext ck)) A.1
      else do
        let r1 ← sampleBytes32
        let r2 ← sampleBytes32
        let idx ← sampleIndexRange S.N_send_tot
        authM5CkCutExp S P idx (some (r1, r2)) A.1
    have hExp : PrfChainKey P (prfCkSendReductionAuth1Key S b A) =
        𝒟[do let bit ← $ᵗ Bool; let b' ← fBranch bit; return (b' == bit)].boolBias := by
      unfold PrfChainKey prfCkExp
      congr 1
      apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool)
      intro bit _
      cases bit
      · simp only [fBranch, Bool.false_eq_true, ↓reduceIte, bind_assoc]
        rw [OracleComp.evalDist_bind_const sampleBytes32]
        apply OracleComp.evalDist_bind_congr_of_support sampleBytes32; intro r1 _
        apply OracleComp.evalDist_bind_congr_of_support sampleBytes32; intro r2 _
        rw [pure_bind, simulateQ_prfCkSendReduction_dist, bind_assoc]
      · simp only [fBranch, ↓reduceIte, pure_bind, bind_assoc]
        apply OracleComp.evalDist_bind_congr_of_support sampleBytes32; intro ck _
        rw [simulateQ_prfCkSendReduction_dist, bind_assoc]
    rw [hExp, evalDist_bool_coin_eq_abs_sub fBranch]
    have hT : 𝒟[fBranch true] =
        𝒟[sampleIndexRange S.N_send_tot >>= fun idx => authM5CkCutExp S P idx none A.1] := by
      simp only [fBranch, ↓reduceIte]
      rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange S.N_send_tot)]
      apply OracleComp.evalDist_bind_congr_of_support; intro idx _
      exact authM5CkCutExp_real_chal S P idx A.1
    have hF : 𝒟[fBranch false] =
        𝒟[sampleIndexRange S.N_send_tot >>= fun idx => authM5CkCutExp S P (idx + 1) none A.1] := by
      simp only [fBranch, Bool.false_eq_true, ↓reduceIte]
      let D : ProbComp (Bytes × Bytes) := do
        let r1 ← sampleBytes32
        let r2 ← sampleBytes32
        pure (r1, r2)
      have h1 : (do
          let r1 ← sampleBytes32
          let r2 ← sampleBytes32
          let idx ← sampleIndexRange S.N_send_tot
          authM5CkCutExp S P idx (some (r1, r2)) A.1) =
          (D >>= fun pair => sampleIndexRange S.N_send_tot >>= fun idx =>
            authM5CkCutExp S P idx (some pair) A.1) := by simp only [D, bind_assoc, pure_bind]
      rw [h1, OracleComp.evalDist_bind_bind_swap D (sampleIndexRange S.N_send_tot)]
      apply OracleComp.evalDist_bind_congr_of_support; intro idx _
      have h2 : (D >>= fun pair => authM5CkCutExp S P idx (some pair) A.1) =
          (do
            let r1 ← sampleBytes32
            let r2 ← sampleBytes32
            authM5CkCutExp S P idx (some (r1, r2)) A.1) := by simp only [D, bind_assoc, pure_bind]
      rw [h2]
      exact authM5CkCutExp_ideal_chal S P idx A.1
    rw [hT, hF, evalDist_sampleIndexRange_bind_true S.N_send_tot hPos,
        evalDist_sampleIndexRange_bind_true S.N_send_tot hPos]

end Proofs.SignalPqxdh.Security
