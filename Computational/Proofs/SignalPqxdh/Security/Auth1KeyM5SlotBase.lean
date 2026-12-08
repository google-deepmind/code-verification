/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SendTag -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5MkSend
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5: Counter-free `G4_unifSend` and Halt-on-Kill Recv-Slot Decomposition

Provides the shared state machines and exact coupling theorems underlying the recv-side
`PrfChainKey` and `PrfMsgKeys` reductions (`Auth1KeyM5SlotPrf.lean`):

- `runAuthM5UnifSend`: counter-free `G4_unifSend` equivalent to `runAuthM5MonB S.N_send_tot`
  for `A : BoundedAdv (AuthAdversary S) b` (`evalDist_monB_end_eq_unifSend`).
- `BKey S` / `MkKey S`: canonical Branch-B1 `(sid, dhRatchet)` and Branch-B2 `(rootKey, dhRatchet)`
  keys, plus `(BKey S, effectiveHkdfSalt)` message-key identifiers.
- `runAuthM5SlotTrack` & `runAuthM5SlotHalt`: per-slot Branch-B forgery games with union bound
  `prob_unifSend_le_sum_slotTrack`, exact halt-on-kill + cache-sanitization equivalence
  `evalDist_slotTrack_eq_slotHalt_real`, and generic one-shot deferred sampling
  `evalDist_slotEager_eq_slotHalt`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh hiding primQ embedUnif embedPrim

namespace Proofs.SignalPqxdh.Security

/-! ## Section 1: Generic `evalDist` projection, `probExpect` sum, and frozen-bisimulation helpers -/

/-- Finite-sum linearity of `probExpect`. -/
theorem probExpect_finset_sum {α ι : Type} (s : Finset ι) (mx : ProbComp α) (f : ι → α → ℝ≥0∞) :
    probExpect mx (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, probExpect mx (f i) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  unfold probExpect
  exact MeasureTheory.lintegral_finsetSum s (fun _ _ => Measurable.of_discrete)

theorem simulateQ_run_query_inl_m5 {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (uq : ℕ)
    (mx : (unifSpec + spec).Range (.inl uq) → OracleComp (unifSpec + spec) α) (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      (liftM (OracleSpec.query (Sum.inl uq)) >>= mx)).run st =
      (($ᵗ Fin (uq + 1)) >>= fun u =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
          (mx u)).run st) := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
    OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map,
    QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply,
    bind_assoc, pure_bind]; rfl

theorem simulateQ_run_query_inr_m5 {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (gq : ι)
    (mx : (unifSpec + spec).Range (.inr gq) → OracleComp (unifSpec + spec) α) (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      (liftM (OracleSpec.query (Sum.inr gq)) >>= mx)).run st =
      ((impl gq).run st >>= fun x =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
          (mx x.1)).run x.2) := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
    OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map]; rfl

/-- `evalDist`-level state-projection equivalence in CPS form (allows dropping lossless unused samples). -/
theorem evalDist_proj_inv_obs_m5 {ι α St1 St2 : Type}
    {QSpec : OracleSpec.{0, 0} ι}
    (proj : St1 → St2)
    (Inv : St1 → Prop)
    (impl1 : QueryImpl QSpec (StateT St1 ProbComp))
    (impl2 : QueryImpl QSpec (StateT St2 ProbComp))
    (hStep : ∀ (gq : ι) (st : St1), Inv st →
      (∀ (f : QSpec.Range gq × St2 → ProbComp Bool),
        𝒟[(impl2 gq).run (proj st) >>= f] =
          𝒟[(impl1 gq).run st >>= fun x => f (x.1, proj x.2)]) ∧
      (∀ x ∈ support ((impl1 gq).run st), Inv x.2))
    (oa : OracleComp (unifSpec + QSpec) α)
    (st : St1) (hInv : Inv st)
    (obs1 : α × St1 → ProbComp Bool)
    (obs2 : α × St2 → ProbComp Bool)
    (hObs : ∀ x : α × St1, Inv x.2 → 𝒟[obs2 (x.1, proj x.2)] = 𝒟[obs1 x]) :
    let full1 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St1 ProbComp) + impl1
    let full2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) + impl2
    𝒟[(simulateQ full2 oa).run (proj st) >>= obs2] =
      𝒟[(simulateQ full1 oa).run st >>= obs1] := by
  intro full1 full2
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hObs (a, st) hInv
  | query_bind q mx ih =>
    rcases q with uq | gq
    · simp only [full1, full2, simulateQ_bind, StateT.run_bind, bind_assoc]
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
        StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, bind_assoc, pure_bind]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun u _ => ih u st hInv)
    · obtain ⟨hStepEq, hStepSupp⟩ := hStep gq st hInv
      simp only [full1, full2, simulateQ_bind, StateT.run_bind, bind_assoc]
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
      refine (hStepEq (fun x => (simulateQ full2 (mx x.1)).run x.2 >>= obs2)).trans ?_
      exact OracleComp.evalDist_bind_congr_of_support ((impl1 gq).run st) _ _ (fun x hx =>
        ih x.1 x.2 (hStepSupp x hx))

/-- Once an invariant predicate `frozen` holds and every subsequent query preserves `frozen` and
    leaves `obs` unchanged, the final `obs` distribution is `𝒟[pure (obs st)]`. -/
theorem evalDist_simulateQ_frozen_const_m5 {ι α St : Type}
    {QSpec : OracleSpec.{0, 0} ι}
    (frozen : St → Prop) (obs : St → Bool)
    (impl : QueryImpl QSpec (StateT St ProbComp))
    (hStep : ∀ (gq : ι) (st : St), frozen st →
      ∀ x ∈ support ((impl gq).run st), frozen x.2 ∧ obs x.2 = obs st)
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) (hF : frozen st) :
    let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl
    𝒟[(simulateQ full oa).run st >>= fun x => pure (obs x.2)] = 𝒟[(pure (obs st) : ProbComp Bool)] := by
  intro full
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind q mx ih =>
    rcases q with uq | gq
    · simp only [full, simulateQ_bind, StateT.run_bind, bind_assoc]
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
        StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, bind_assoc, pure_bind]
      rw [OracleComp.evalDist_bind_congr_of_support _ _ _ (fun u _ => ih u st hF)]
      exact OracleComp.evalDist_bind_const _ (pure (obs st))
    · simp only [full, simulateQ_bind, StateT.run_bind, bind_assoc]
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
      rw [OracleComp.evalDist_bind_congr_of_support ((impl gq).run st) _ (fun _ => pure (obs st)) (fun x hx => by
        obtain ⟨hFx, hObs⟩ := hStep gq st hF x hx
        rw [ih x.1 x.2 hFx, hObs])]
      exact OracleComp.evalDist_bind_const ((impl gq).run st) (pure (obs st))

/-- Two oracle implementations that agree (up to an unfrozen relation `R`) before reaching a
    frozen kill state, and freeze `obs` thereafter (even if the kill step returns different
    responses `r1 ≠ r2`), produce identical distributions on `obs`. -/
theorem evalDist_frozen_bisim_m5 {ι α St1 St2 : Type}
    {QSpec : OracleSpec.{0, 0} ι}
    (R : St1 → St2 → Prop)
    (frozen1 : St1 → Prop) (frozen2 : St2 → Prop)
    (obs1 : St1 → Bool) (obs2 : St2 → Bool)
    (impl1 : QueryImpl QSpec (StateT St1 ProbComp))
    (impl2 : QueryImpl QSpec (StateT St2 ProbComp))
    (hFrozen1 : ∀ gq s1, frozen1 s1 → ∀ x ∈ support ((impl1 gq).run s1), frozen1 x.2 ∧ obs1 x.2 = obs1 s1)
    (hFrozen2 : ∀ gq s2, frozen2 s2 → ∀ x ∈ support ((impl2 gq).run s2), frozen2 x.2 ∧ obs2 x.2 = obs2 s2)
    (hObsR : ∀ s1 s2, R s1 s2 → obs1 s1 = obs2 s2)
    (hStep : ∀ gq s1 s2, R s1 s2 →
      (∀ (f1 : QSpec.Range gq × St1 → ProbComp Bool) (f2 : QSpec.Range gq × St2 → ProbComp Bool),
        (∀ r a b, R a b → 𝒟[f1 (r, a)] = 𝒟[f2 (r, b)]) →
        (∀ r1 r2 a b, frozen1 a → frozen2 b → obs1 a = obs2 b → 𝒟[f1 (r1, a)] = 𝒟[f2 (r2, b)]) →
        𝒟[(impl1 gq).run s1 >>= f1] = 𝒟[(impl2 gq).run s2 >>= f2]))
    (oa : OracleComp (unifSpec + QSpec) α) (s1 : St1) (s2 : St2) (hR : R s1 s2) :
    let full1 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St1 ProbComp) + impl1
    let full2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) + impl2
    𝒟[(simulateQ full1 oa).run s1 >>= fun x => pure (obs1 x.2)] =
      𝒟[(simulateQ full2 oa).run s2 >>= fun x => pure (obs2 x.2)] := by
  intro full1 full2
  induction oa using OracleComp.inductionOn generalizing s1 s2 with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, hObsR s1 s2 hR]
  | query_bind q mx ih =>
    rcases q with uq | gq
    · simp only [full1, full2, simulateQ_bind, StateT.run_bind, bind_assoc]
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
        StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, bind_assoc, pure_bind]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun u _ => ih u s1 s2 hR)
    · simp only [full1, full2, simulateQ_bind, StateT.run_bind, bind_assoc]
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
      refine hStep gq s1 s2 hR _ _ (fun r a b hRab => ih r a b hRab)
        (fun r1 r2 a b hfa hfb hObsEq => ?_)
      rw [evalDist_simulateQ_frozen_const_m5 frozen1 obs1 impl1 hFrozen1 _ a hfa,
          evalDist_simulateQ_frozen_const_m5 frozen2 obs2 impl2 hFrozen2 _ b hfb,
          hObsEq]

/-! ## Section 2: Counter-free `G4_unifSend` (`runAuthM5UnifSend`) -/

/-- State for counter-free `G4_unifSend` (all ideal sends use uniform 8-byte tags). -/
structure AuthM5UnifSendState (S : Setup) where
  mst           : AuthM5State S
  nonB2RootKeys : List Bytes := []
  forgedBNoHit  : Bool := false

@[expose] def AuthM5UnifSendState.empty (S : Setup) (secb : Bool) : AuthM5UnifSendState S :=
  { mst := AuthM5State.empty S secb }

/-- Completes a prepared M5 send with uniform 8-byte AEAD tags on every ideal send. -/
@[expose] def finishUnifSendPure {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes) :
    ProbComp (AuthResponse × AuthM5State S × List Bytes) :=
  let nonB2' := if p.isIdealSend then nonB2 else p.drKey.rootKey :: nonB2
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { mst.hyb with base := { mst.hyb.base with
        roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
  (if p.isIdealSend then do
      let ms ← sampleBytes32
      let cn ← sampleBytes32
      pure (ms, cn)
    else
      pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)) >>= fun (mkSeed, ck1_1) =>
  match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none => pure (.noneResp, mstPersisted, nonB2')
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
    if p.isIdealSend then
      sampleMessageKeys80 >>= fun mk =>
      let ct0 := P.aeadEnc mk ad p.msgPlain
      sampleBytes32 >>= fun t =>
      let aeadCt := etmBody ct0 ++ t.take 8
      let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
        p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
        p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
        p.roCache' p.rootRoCache' mst
      pure (r.1, r.2, nonB2')
    else
      let mk := P.deriveMsgKeys mkSeed spqrSalt?
      let aeadCt := P.aeadEnc mk ad p.msgPlain
      let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
        p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
        p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
        p.roCache' p.rootRoCache' mst
      pure (r.1, r.2, nonB2')

/-- `PrimBaseSpec` version of `finishUnifSendPure` (at most 5 primitive queries). -/
@[expose] def finishUnifSendPrim {S : Setup} (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes) :
    OracleComp PrimBaseSpec (AuthResponse × AuthM5State S × List Bytes) :=
  let nonB2' := if p.isIdealSend then nonB2 else p.drKey.rootKey :: nonB2
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { mst.hyb with base := { mst.hyb.base with
        roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
  (if p.isIdealSend then do
      let ms ← embedUnif sampleBytes32
      let cn ← embedUnif sampleBytes32
      pure (ms, cn)
    else do
      let ms ← primQ (.chainKdfSeed p.ck1_0)
      let cn ← primQ (.chainKdfNext p.ck1_0)
      pure (ms, cn)) >>= fun (mkSeed, ck1_1) =>
  primQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun (sp? : Option (Bytes × Option Bytes × Bytes)) =>
  match sp? with
  | none => pure (.noneResp, mstPersisted, nonB2')
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
    if p.isIdealSend then
      embedUnif sampleMessageKeys80 >>= fun mk =>
      primQ (.aeadEnc mk ad p.msgPlain) >>= fun (ct0 : Bytes) =>
      embedUnif sampleBytes32 >>= fun t =>
      let aeadCt := etmBody ct0 ++ t.take 8
      let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
        p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
        p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
        p.roCache' p.rootRoCache' mst
      pure (r.1, r.2, nonB2')
    else
      primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun (mk : MessageKeys) =>
      primQ (.aeadEnc mk ad p.msgPlain) >>= fun (aeadCt : Bytes) =>
      let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
        p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
        p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
        p.roCache' p.rootRoCache' mst
      pure (r.1, r.2, nonB2')

theorem primBounded_finishUnifSendPrim {S : Setup} (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes) :
    PrimBounded (finishUnifSendPrim p mst nonB2) 5 := by
  unfold finishUnifSendPrim; dsimp only
  cases p.isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine primBounded_bind_le 3
      (primBounded_bind_le 1 (primBounded_primQ _) (fun _ =>
        primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)) (by omega)
        : PrimBounded _ 2)
      (fun _ => ?_) (by omega)
    refine primBounded_bind_le 2 (primBounded_primQ _) (fun sp? => ?_) (by omega)
    cases sp? with
    | none => exact primBounded_pure'
    | some sp =>
      rcases sp with ⟨_, _, _⟩; dsimp only
      refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
      exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)
  · simp only [↓reduceIte]
    refine primBounded_bind_le 5
      (primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ =>
        primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)) (by omega)
        : PrimBounded _ 0)
      (fun _ => ?_) (by omega)
    refine primBounded_bind_le 4 (primBounded_primQ _) (fun sp? => ?_) (by omega)
    cases sp? with
    | none => exact primBounded_pure'
    | some sp =>
      rcases sp with ⟨_, _, _⟩; dsimp only
      refine primBounded_bind_le 4 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
      refine primBounded_bind_le 3 (primBounded_primQ _) (fun _ => ?_) (by omega)
      exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)

theorem simulateQ_finishUnifSendPrim {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes) :
    simulateQ (primBaseImpl P) (finishUnifSendPrim p mst nonB2) =
      finishUnifSendPure P p mst nonB2 := by
  unfold finishUnifSendPrim finishUnifSendPure; dsimp only
  cases p.isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [simulateQ_bind, simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind, simulateQ_pure, pure_bind,
      simulateQ_bind, simulateQ_primQ_spqrInitSend_m5, pure_bind]
    cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => simp only [pure_bind, simulateQ_pure]
    | some sp =>
      rcases sp with ⟨_, _, _⟩; dsimp only
      rw [pure_bind, simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
        simulateQ_bind, simulateQ_primQ_aeadEnc_m5, pure_bind, simulateQ_pure]
  · simp only [↓reduceIte]
    rw [simulateQ_bind, simulateQ_bind, simulateQ_embedUnif, bind_assoc, bind_assoc]
    refine bind_congr fun ms => ?_
    rw [simulateQ_bind, simulateQ_embedUnif, bind_assoc, bind_assoc]
    refine bind_congr fun cn => ?_
    rw [simulateQ_pure, pure_bind, pure_bind, simulateQ_bind, simulateQ_primQ_spqrInitSend_m5, pure_bind]
    cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => simp only [simulateQ_pure]
    | some sp =>
      rcases sp with ⟨_, _, _⟩; dsimp only
      rw [simulateQ_bind, simulateQ_embedUnif]
      refine bind_congr fun mk => ?_
      rw [simulateQ_bind, simulateQ_primQ_aeadEnc_m5, pure_bind, simulateQ_bind, simulateQ_embedUnif]
      refine bind_congr fun t => ?_
      simp only [simulateQ_pure]

theorem finishUnifSendPure_cache {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes) :
    finishUnifSendPure P p (cacheAuthAdvKeysM5 P mst) nonB2 =
      Prod.map id (Prod.map (cacheAuthAdvKeysM5 P) id) <$> finishUnifSendPure P p mst nonB2 := by
  unfold finishUnifSendPure; dsimp only
  have hFin : ∀ isId mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt,
      finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer isId
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg
        mk ad aeadCt p.msgPlain p.roCache' p.rootRoCache' (cacheAuthAdvKeysM5 P mst) =
      Prod.map id (cacheAuthAdvKeysM5 P)
        (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer isId
          p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
          p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg
          mk ad aeadCt p.msgPlain p.roCache' p.rootRoCache' mst) := by
    intro isId mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt
    unfold finishAuthM5SendNoP cacheAuthAdvKeysM5; dsimp only
    cases p.peerPrincipal?.isSome <;> rfl
  cases hId : p.isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => simp [cacheAuthAdvKeysM5]
    | some sp => rcases sp with ⟨_, _, _⟩; dsimp only; rw [hFin]; simp
  · simp only [↓reduceIte, map_bind, bind_assoc]
    refine bind_congr fun ms => bind_congr fun cn => ?_
    simp only [pure_bind]
    cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => simp [cacheAuthAdvKeysM5]
    | some sp =>
      rcases sp with ⟨_, _, _⟩; dsimp only
      simp only [map_bind]
      refine bind_congr fun mk => bind_congr fun t => ?_
      rw [hFin]; simp

theorem finishUnifSendPure_valid {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes)
    (hV : ValidAuthM5 S P mst) (hIs : IsSendSessionId S p.sid)
    (hFresh : mst.hyb.base.usedSendSessions.contains p.sid = false) :
    ∀ x ∈ support (finishUnifSendPure P p mst nonB2), ValidAuthM5 S P x.2.1 := by
  intro x hx
  unfold finishUnifSendPure at hx; dsimp only at hx
  cases hId : p.isIdealSend
  · rw [hId] at hx; simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hx
    cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none =>
      rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
    | some sp =>
      rcases sp with ⟨_, _, _⟩; rw [hSp] at hx
      simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact hV.finishSend p.sid hIs hFresh p.uEntry p.peerPrincipal? p.isFreshPeer false
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 _ _ _ _ _ _ _ p.msgPlain
        p.roCache' p.rootRoCache'
  · rw [hId] at hx; simp only [↓reduceIte, bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨ms, _, cn, _, hx⟩
    cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none =>
      rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
    | some sp =>
      rcases sp with ⟨_, _, _⟩; rw [hSp] at hx
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨mk, _, t, _, rfl⟩
      exact hV.finishSend p.sid hIs hFresh p.uEntry p.peerPrincipal? p.isFreshPeer true
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 _ _ _ _ _ _ _ p.msgPlain
        p.roCache' p.rootRoCache'

/-- Receive schedule for counter-free `G4_unifSend` factored via `PreparedAuthM5Recv`. -/
@[expose] def evalAuthM5UnifRecvSchedule {S : Setup} (P : Primitives)
    (mst : AuthM5State S) (nonB2 : List Bytes) (p : PreparedAuthM5Recv S) :
    ProbComp (AuthM5RecvScheduleRes S × List Bytes × Bool) :=
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), nonB2, false)
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), nonB2, false)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), nonB2, false)
    else
      evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun ((_, ck1_0), irc') =>
      let fB : Bool :=
        match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none => false
        | some (_, spqrSalt?) =>
          (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt).isSome
      pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache), nonB2, fB)
  | none =>
    evalHkdfOrRo true P st.roCache p.secrets >>= fun (drKey, roCache') =>
    evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      let fB : Bool :=
        if nonB2.contains drKey.rootKey then false
        else
          match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => false
          | some (_, spqrSalt?) =>
            (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt).isSome
      pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2, fB)
    else
      let nonB2' := drKey.rootKey :: nonB2
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2', false)
      | some (_pqrStB, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk p.ad p.msg.aeadCt with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2', false)
        | some pt =>
          pure ((some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2', false)

@[expose] def authM5UnifSendStep (S : Setup) (P : Primitives) (q : AuthQuery S)
    (uSt : AuthM5UnifSendState S) : ProbComp (AuthResponse × AuthM5UnifSendState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, uSt)
    else
      prepareAuthM5SendPure false false P (.sendOPK u i) u bundle m0 m1 uSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, uSt)
      | some p =>
        finishUnifSendPure P p uSt.mst uSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { uSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, uSt)
    else
      prepareAuthM5SendPure false false P (.sendNoOPK u i) u bundle m0 m1 uSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, uSt)
      | some p =>
        finishUnifSendPure P p uSt.mst uSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { uSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure false P k j o msg uSt.mst with
    | none => pure (.noneResp, uSt)
    | some p =>
      evalAuthM5UnifRecvSchedule P uSt.mst uSt.nonB2RootKeys p >>= fun (schedRes, nonB2', fB) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, { mst := mst', nonB2RootKeys := nonB2', forgedBNoHit := uSt.forgedBNoHit || fB })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure false P k j l msg uSt.mst with
    | none => pure (.noneResp, uSt)
    | some p =>
      evalAuthM5UnifRecvSchedule P uSt.mst uSt.nonB2RootKeys p >>= fun (schedRes, nonB2', fB) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, { mst := mst', nonB2RootKeys := nonB2', forgedBNoHit := uSt.forgedBNoHit || fB })
  | .roRootQuery rk dh =>
    authM5Step .g4_fn false S P (.roRootQuery rk dh) uSt.mst >>= fun (resp, mst') =>
    pure (resp, { uSt with mst := mst', nonB2RootKeys := rk :: uSt.nonB2RootKeys })
  | q_other =>
    authM5Step .g4_fn false S P q_other uSt.mst >>= fun (resp, mst') =>
    pure (resp, { uSt with mst := mst' })

@[expose] def pqxdhAuthM5UnifSendImpl (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5UnifSendState S) ProbComp) :=
  fun q => StateT.mk (authM5UnifSendStep S P q)

@[expose] def runAuthM5UnifSend (S : Setup) (P : Primitives) (A : AuthAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5UnifSendState S) ProbComp) +
    pqxdhAuthM5UnifSendImpl S P
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5UnifSendState.empty S secb)
  return finalSt.forgedBNoHit

private def projMonBToUnif {S : Setup} (bSt : AuthM5MonBState S) : AuthM5UnifSendState S :=
  { mst := bSt.mst, nonB2RootKeys := bSt.nonB2RootKeys, forgedBNoHit := bSt.forgedBNoHit }

private theorem authM5MonBSendStep_eq_unif_of_lt {S : Setup} (P : Primitives)
    (unifCutoff : Nat) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (m0 m1 : Bytes) (bSt : AuthM5MonBState S) (hLt : bSt.sendCount < unifCutoff) :
    Prod.map id projMonBToUnif <$>
      authM5MonBSendStep unifCutoff S P sid u bundle m0 m1 bSt =
    (prepareAuthM5SendPure false false P sid u bundle m0 m1 bSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, projMonBToUnif bSt)
      | some p =>
        finishUnifSendPure P p bSt.mst bSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { projMonBToUnif bSt with mst := mst', nonB2RootKeys := nonB2' })) := by
  unfold authM5MonBSendStep prepareAuthM5SendPure; dsimp only
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases m0.length != m1.length
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases bSt.mst.hyb.base.usedSendSessions.contains sid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [projMonBToUnif]
      | some up =>
        rcases up with ⟨_, uEntry⟩; dsimp only
        generalize findHonestPrincipal P bSt.mst.hyb.base.principals bundle.ikB = peerP?
        rcases peerP? with _ | ⟨pIdx, pE⟩
        · dsimp only
          cases (m0 != m1)
          · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            cases koskBundleOk P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles
                bSt.mst.hyb.base.opkEntries bSt.mst.hyb.base.advKeys bundle
            · simp [projMonBToUnif]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc]
              refine bind_congr fun ekASk => bind_congr fun kemCoins => bind_congr fun ephASk => bind_congr fun spqrCoins => ?_
              cases (P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                  P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
              · simp [projMonBToUnif]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases P.kemEncaps bundle.pqspkB kemCoins with
                | none => simp [projMonBToUnif]
                | some km =>
                  rcases km with ⟨ss, kemCt⟩; dsimp only; unfold sampleSendDrKeyPure sampleSendRkPure
                  simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                      finishUnifSendPure, finishAuthM5SendNoP_eq P, map_bind, bind_assoc]
                  refine bind_congr fun dkp => bind_congr fun rkp => ?_
                  rcases dkp with ⟨drKey, _⟩; rcases rkp with ⟨⟨_, _⟩, _⟩; simp only [pure_bind]
                  cases P.spqrInitSend drKey.pqrKey spqrCoins with | none => simp [projMonBToUnif] | some sp => rcases sp with ⟨_, _, _⟩; simp [projMonBToUnif]
          · simp [projMonBToUnif]
        · dsimp only
          cases (!(!pE.corrupted) && (m0 != m1))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases koskBundleOk P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles
                bSt.mst.hyb.base.opkEntries bSt.mst.hyb.base.advKeys bundle
            · simp [projMonBToUnif]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc]
              refine bind_congr fun ekASk => bind_congr fun kemCoins => bind_congr fun ephASk => bind_congr fun spqrCoins => ?_
              cases (P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                  P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
              · simp [projMonBToUnif]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases P.kemEncaps bundle.pqspkB kemCoins with
                | none => simp [projMonBToUnif]
                | some km =>
                  rcases km with ⟨ss, kemCt⟩; dsimp only; unfold sampleSendDrKeyPure sampleSendRkPure
                  simp only [Option.isSome_some, Bool.true_and, finishUnifSendPure, finishAuthM5SendNoP_eq P]
                  generalize (!pE.corrupted ||
                      (checkBundleSpkHonIdeal P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles bundle &&
                    (checkBundleProvenanceExact P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles bSt.mst.hyb.base.opkEntries bundle).2.2)) = isId
                  cases isId
                  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc]
                    refine bind_congr fun dkp => bind_congr fun rkp => ?_
                    rcases dkp with ⟨drKey, _⟩; rcases rkp with ⟨⟨_, _⟩, _⟩; simp only [pure_bind]
                    cases P.spqrInitSend drKey.pqrKey spqrCoins with | none => simp [projMonBToUnif] | some sp => rcases sp with ⟨_, _, _⟩; simp [projMonBToUnif]
                  · simp only [decide_eq_true hLt, Bool.and_self, ↓reduceIte, map_bind, bind_assoc, pure_bind]
                    refine bind_congr fun dk => bind_congr fun r => bind_congr fun c => bind_congr fun ms => bind_congr fun cn => ?_
                    cases P.spqrInitSend dk.pqrKey spqrCoins with
                    | none => simp [projMonBToUnif]
                    | some sp => rcases sp with ⟨_, _, _⟩; dsimp only; simp only [map_bind, bind_assoc]; exact bind_congr fun _ => bind_congr fun _ => by simp [projMonBToUnif]
          · simp [projMonBToUnif]
    · simp [projMonBToUnif]
  · simp [projMonBToUnif]

private theorem authM5MonBSendStep_sendCount_eq {S : Setup} (P : Primitives)
    (unifCutoff : Nat) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (m0 m1 : Bytes) (bSt : AuthM5MonBState S) :
    ∀ x ∈ support (authM5MonBSendStep unifCutoff S P sid u bundle m0 m1 bSt),
      x.2.sendCount = bSt.sendCount + 1 := by
  intro x hx
  unfold authM5MonBSendStep at hx; dsimp only at hx
  cases h1 : (m0.length != m1.length)
  · rw [h1] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
    cases h2 : (bSt.mst.hyb.base.usedSendSessions.contains sid)
    · rw [h2] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
      cases hU : bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rw [hU] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      | some up =>
        rcases up with ⟨_, uEntry⟩; rw [hU] at hx; dsimp only at hx
        generalize findHonestPrincipal P bSt.mst.hyb.base.principals bundle.ikB = peerP? at hx
        rcases peerP? with _ | ⟨pIdx, pE⟩ <;> dsimp only at hx
        · cases h3 : (m0 != m1)
          · rw [h3] at hx; simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hx
            cases h4 : koskBundleOk P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles
                bSt.mst.hyb.base.opkEntries bSt.mst.hyb.base.advKeys bundle
            · rw [h4] at hx; simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
            · rw [h4] at hx; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hx
              rcases hx with ⟨ekASk, _, kemCoins, _, ephASk, _, spqrCoins, _, hx⟩
              cases h5 : (P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                  P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
              · rw [h5] at hx; simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
              · rw [h5] at hx; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx
                cases hK : P.kemEncaps bundle.pqspkB kemCoins with
                | none => rw [hK] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
                | some km =>
                  rcases km with ⟨_, _⟩; rw [hK] at hx; dsimp only at hx
                  simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                    MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
                  rcases hx with ⟨dkp, _, _, _, _, rfl, hx⟩
                  cases hSp : P.spqrInitSend dkp.1.pqrKey spqrCoins with
                  | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
                  | some sp => rcases sp with ⟨_, _, _⟩; rw [hSp] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, rfl, _, rfl, rfl⟩; rfl
          · rw [h3] at hx; simp only [Bool.not_false, Bool.true_and, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        · cases h3 : (!(!pE.corrupted) && (m0 != m1))
          · rw [h3] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
            cases h4 : koskBundleOk P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles
                bSt.mst.hyb.base.opkEntries bSt.mst.hyb.base.advKeys bundle
            · rw [h4] at hx; simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
            · rw [h4] at hx; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hx
              rcases hx with ⟨ekASk, _, kemCoins, _, ephASk, _, spqrCoins, _, hx⟩
              cases h5 : (P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                  P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
              · rw [h5] at hx; simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
              · rw [h5] at hx; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx
                cases hK : P.kemEncaps bundle.pqspkB kemCoins with
                | none => rw [hK] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
                | some km =>
                  rcases km with ⟨_, _⟩; rw [hK] at hx; dsimp only at hx
                  simp only [Option.isSome_some, Bool.true_and] at hx
                  generalize (!pE.corrupted ||
                      (checkBundleSpkHonIdeal P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles bundle &&
                    (checkBundleProvenanceExact P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles bSt.mst.hyb.base.opkEntries bundle).2.2)) = isId at hx
                  cases isId
                  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind,
                        support_pure, Set.mem_singleton_iff] at hx
                    rcases hx with ⟨dkp, _, _, _, _, rfl, hx⟩
                    cases hSp : P.spqrInitSend dkp.1.pqrKey spqrCoins with
                    | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
                    | some sp => rcases sp with ⟨_, _, _⟩; rw [hSp] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, rfl, _, rfl, rfl⟩; rfl
                  · simp only [↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
                    rcases hx with ⟨dk, _, _, rfl, _, _, _, _, _, rfl, _, _, _, _, _, rfl, hx⟩
                    cases hSp : P.spqrInitSend dk.pqrKey spqrCoins with
                    | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
                    | some sp =>
                      rcases sp with ⟨_, _, _⟩; rw [hSp] at hx; simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
                      cases hLt : decide (bSt.sendCount < unifCutoff)
                      · rw [hLt] at hx; simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, rfl, rfl⟩; rfl
                      · rw [hLt] at hx; simp only [Bool.true_and, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, _, rfl, rfl⟩; rfl
          · rw [h3] at hx; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    · rw [h2] at hx; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
  · rw [h1] at hx; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl

private theorem evalAuthM5MonBRecvSchedule_eq_unif {S : Setup} (P : Primitives)
    (bSt : AuthM5MonBState S) (hstDec : AuthHybridState S)
    (kE : PrincipalEntry) (bE : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) (tag : AuthM5RecvTag S) :
    let st := hstDec.base
    let p : PreparedAuthM5Recv S := {
      kEntry := kE, bEntry := bE, opkPk? := opkPk?,
      hstDec := hstDec,
      matchedSess? := hstDec.idealSessions.find?
        (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opkPk? bE.pqspkPk msg.hdr),
      sameEph := match hstDec.idealSessions.find?
        (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opkPk? bE.pqspkPk msg.hdr) with
        | some s => P.pow8 msg.ephAPk == P.pow8 s.ephAPk | none => false,
      isUncorruptedHonestSender := match findHonestPrincipal P st.principals msg.hdr.ikAPk with
        | some (_, sE) => !sE.corrupted | none => false,
      secrets := secrets,
      dhRatchet := P.x25519 bE.spkSk msg.ephAPk,
      ad := firstMsgAD msg.hdr.ikAPk kE.ikAPk msg.ephAPk msg.pqRatchetMsg,
      msg := msg, tag := tag }
    evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := hstDec } } kE bE opkPk? secrets msg =
      evalAuthM5UnifRecvSchedule P bSt.mst bSt.nonB2RootKeys p := by
  dsimp only [evalAuthM5MonBRecvSchedule, evalAuthM5UnifRecvSchedule]
  cases hstDec.idealSessions.find?
      (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opkPk? bE.pqspkPk msg.hdr) with
  | some s =>
    dsimp only
    by_cases hSame : P.pow8 msg.ephAPk == P.pow8 s.ephAPk
    · simp only [hSame, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr hSame, Bool.false_eq_true, ↓reduceIte]; rfl
  | none =>
    dsimp only
    refine bind_congr fun dkp => bind_congr fun rkp => ?_
    cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
    | none => rfl
    | some sp =>
      rcases sp with ⟨_, sE⟩; dsimp only
      by_cases hC : sE.corrupted = true
      · simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [Bool.eq_false_iff.mpr hC, Bool.not_false, ↓reduceIte]; rfl

private theorem authM5MonBStep_recvOPK_eq_unif {S : Setup} (P : Primitives)
    (unifCutoff : Nat) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (msg : PreKeyMsg) (bSt : AuthM5MonBState S) :
    Prod.map id projMonBToUnif <$>
      authM5MonBStep unifCutoff S P (.recvOPK k j o msg) bSt =
    authM5UnifSendStep S P (.recvOPK k j o msg) (projMonBToUnif bSt) := by
  unfold authM5MonBStep authM5UnifSendStep prepareAuthM5RecvOPKPure; dsimp only [projMonBToUnif]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split; · simp [projMonBToUnif]
  split; · simp [projMonBToUnif]
  split; · simp [projMonBToUnif]
  cases bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => simp [projMonBToUnif]
  | some kp =>
    cases bSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => simp [projMonBToUnif]
    | some bp =>
      cases bSt.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => simp [projMonBToUnif]
      | some op =>
        rcases kp with ⟨_, kE⟩; rcases bp with ⟨_, bE⟩; rcases op with ⟨_, oE⟩; dsimp only
        split; · simp [projMonBToUnif]
        split; · simp [projMonBToUnif]
        cases P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
        | none => simp [projMonBToUnif]
        | some ss =>
          dsimp only
          rw [evalAuthM5MonBRecvSchedule_eq_unif P bSt _ kE bE (some oE.opkPk) _ msg (.opk k j o kE bE oE _ msg _),
              map_bind]
          exact bind_congr fun r => by simp [projMonBToUnif, AuthM5RecvTag.finishPure]

private theorem authM5MonBStep_recvNoOPK_eq_unif {S : Setup} (P : Primitives)
    (unifCutoff : Nat) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (msg : PreKeyMsg) (bSt : AuthM5MonBState S) :
    Prod.map id projMonBToUnif <$>
      authM5MonBStep unifCutoff S P (.recvNoOPK k j l msg) bSt =
    authM5UnifSendStep S P (.recvNoOPK k j l msg) (projMonBToUnif bSt) := by
  unfold authM5MonBStep authM5UnifSendStep prepareAuthM5RecvNoOPKPure; dsimp only [projMonBToUnif]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split; · simp [projMonBToUnif]
  split; · simp [projMonBToUnif]
  split; · simp [projMonBToUnif]
  cases bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => simp [projMonBToUnif]
  | some kp =>
    cases bSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => simp [projMonBToUnif]
    | some bp =>
      rcases kp with ⟨_, kE⟩; rcases bp with ⟨_, bE⟩; dsimp only
      split; · simp [projMonBToUnif]
      cases P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
      | none => simp [projMonBToUnif]
      | some ss =>
        dsimp only
        rw [evalAuthM5MonBRecvSchedule_eq_unif P bSt _ kE bE none _ msg (.noOpk k j l kE bE _ msg _), map_bind]
        exact bind_congr fun r => by simp [projMonBToUnif, AuthM5RecvTag.finishPure]

private theorem authM5MonBStep_sendCount_eq {S : Setup} (P : Primitives)
    (unifCutoff : Nat) (gq : AuthQuery S) (bSt : AuthM5MonBState S) :
    ∀ x ∈ support (authM5MonBStep unifCutoff S P gq bSt),
      x.2.sendCount = if isAuthSendQuery (.inr gq) then bSt.sendCount + 1 else bSt.sendCount := by
  intro x hx
  cases gq with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    simp only [isAuthSendQuery, ↓reduceIte]; unfold authM5MonBStep at hx; dsimp only at hx
    split at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    · exact authM5MonBSendStep_sendCount_eq P unifCutoff _ u bundle m0 m1 bSt x hx
  | recvOPK k j o msg =>
    simp only [isAuthSendQuery, ↓reduceIte]; unfold authM5MonBStep at hx; dsimp only at hx
    repeat (split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl)
    cases h1 : bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rw [h1] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    | some _ =>
      rw [h1] at hx; dsimp only at hx
      cases h2 : bSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rw [h2] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      | some _ =>
        rw [h2] at hx; dsimp only at hx
        cases h3 : bSt.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => rw [h3] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        | some _ =>
          rw [h3] at hx; dsimp only at hx
          repeat (split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl)
          cases hK : P.kemDecaps _ msg.hdr.kemCt with
          | none => rw [hK] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
          | some _ => rw [hK] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  | recvNoOPK k j l msg =>
    simp only [isAuthSendQuery, ↓reduceIte]; unfold authM5MonBStep at hx; dsimp only at hx
    repeat (split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl)
    cases h1 : bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rw [h1] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    | some _ =>
      rw [h1] at hx; dsimp only at hx
      cases h2 : bSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rw [h2] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      | some _ =>
        rw [h2] at hx; dsimp only at hx
        split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        cases hK : P.kemDecaps _ msg.hdr.kemCt with
        | none => rw [hK] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        | some _ => rw [hK] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    simp only [isAuthSendQuery, ↓reduceIte]; unfold authM5MonBStep at hx; dsimp only at hx
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl

/-- For any bounded adversary `A`, `runAuthM5MonB S.N_send_tot` coincides identically with
    counter-free `runAuthM5UnifSend`. -/
theorem evalDist_monB_end_eq_unifSend (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[runAuthM5MonB S.N_send_tot S P A.1] = 𝒟[runAuthM5UnifSend S P A.1] := by
  unfold runAuthM5MonB runAuthM5UnifSend
  apply congrArg evalDist
  refine bind_congr fun secb => ?_
  have hProj := simulateQ_proj_bound_obs_m5
    (pred := isAuthSendQuery)
    (proj := projMonBToUnif)
    (Inv := fun k (bSt : AuthM5MonBState S) => bSt.sendCount + k ≤ S.N_send_tot)
    (impl1 := pqxdhAuthM5MonBImpl S.N_send_tot S P)
    (impl2 := pqxdhAuthM5UnifSendImpl S P)
    (fun hLe hI => by omega)
    (fun gq k bSt hInv hPos => by
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [pqxdhAuthM5MonBImpl, pqxdhAuthM5UnifSendImpl, StateT.run_mk]
        cases gq with
        | sendOPK u i bundle m0 m1 =>
          have hLt : bSt.sendCount < S.N_send_tot := by have := hPos trivial; omega
          unfold authM5MonBStep authM5UnifSendStep; dsimp only [projMonBToUnif]
          split
          · simp [projMonBToUnif]
          · exact (authM5MonBSendStep_eq_unif_of_lt P S.N_send_tot (.sendOPK u i) u bundle m0 m1 bSt hLt).symm
        | sendNoOPK u i bundle m0 m1 =>
          have hLt : bSt.sendCount < S.N_send_tot := by have := hPos trivial; omega
          unfold authM5MonBStep authM5UnifSendStep; dsimp only [projMonBToUnif]
          split
          · simp [projMonBToUnif]
          · exact (authM5MonBSendStep_eq_unif_of_lt P S.N_send_tot (.sendNoOPK u i) u bundle m0 m1 bSt hLt).symm
        | recvOPK k j o msg =>
          exact (authM5MonBStep_recvOPK_eq_unif P S.N_send_tot k j o msg bSt).symm
        | recvNoOPK k j l msg =>
          exact (authM5MonBStep_recvNoOPK_eq_unif P S.N_send_tot k j l msg bSt).symm
        | roRootQuery rk dh =>
          unfold authM5MonBStep authM5UnifSendStep; dsimp only [projMonBToUnif]
          simp only [map_bind]; refine bind_congr fun r => by simp [projMonBToUnif]
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | revealDhSecrets =>
          unfold authM5MonBStep authM5UnifSendStep; dsimp only [projMonBToUnif]
          simp only [map_bind]; refine bind_congr fun r => by simp [projMonBToUnif]
      · have hCnt := authM5MonBStep_sendCount_eq P S.N_send_tot gq bSt x hx
        by_cases hs : isAuthSendQuery (.inr gq)
        · have hk : 0 < k := hPos hs
          simp only [hs, ↓reduceIte] at hCnt ⊢; omega
        · simp only [hs, ↓reduceIte] at hCnt ⊢; omega)
    A.1.run S.N_send_tot A.2.2.1 (AuthM5MonBState.empty S secb) (by simp [AuthM5MonBState.empty])
    (fun x => pure x.2.forgedBNoHit) (fun x => pure x.2.forgedBNoHit) (fun _ _ _ => rfl)
  exact hProj.symm

/-! ## Section 3: Branch-B keys, slot tracking, and halt-on-kill slot game -/

/-- Canonical Branch-B key: `.inl (sid, dhRatchet)` (Branch B1) or `.inr (rootKey, dhRatchet)` (Branch B2). -/
abbrev BKey (S : Setup) := Sum (SessionId S × Bytes) (Bytes × Bytes)

/-- Canonical Branch-B message-key identifier `(bk, effectiveHkdfSalt)`. -/
abbrev MkKey (S : Setup) := BKey S × List.Vector UInt8 32

/-- True iff `tk?` is a Branch-B2 target key whose root key equals `rk`. -/
@[expose] def isTargetB2RootKey {S : Setup} (tk? : Option (BKey S)) (rk : Bytes) : Bool :=
  match tk? with
  | some (.inr (rk', _)) => rk' == rk
  | _ => false

/-- Lazy random table for a single slot's message keys indexed by 32-byte effective HKDF salt. -/
@[expose] def evalTargetMkCache
    (cache : List (List.Vector UInt8 32 × MessageKeys))
    (effSalt : List.Vector UInt8 32) :
    ProbComp (MessageKeys × List (List.Vector UInt8 32 × MessageKeys)) :=
  match cache.find? (fun (s, _) => s == effSalt) with
  | some (_, mk) => pure (mk, cache)
  | none => do
    let mk ← sampleMessageKeys80
    pure (mk, (effSalt, mk) :: cache)

/-- State for tracking all born Branch-B keys and their forging birth indices on top of `G4_unifSend`. -/
structure AuthM5AllSlotsState (S : Setup) where
  mst           : AuthM5State S
  nonB2RootKeys : List Bytes := []
  bornKeys      : List (BKey S × Nat) := []
  forgedSlots   : List Nat := []
  forgedBNoHit  : Bool := false

@[expose] def AuthM5AllSlotsState.empty (S : Setup) (secb : Bool) : AuthM5AllSlotsState S :=
  { mst := AuthM5State.empty S secb }

/-- Records `bk` in `bornKeys` (assigning birth index `bornKeys.length` if new) and returns its index. -/
@[expose] def recordBKey {S : Setup} (bornKeys : List (BKey S × Nat)) (bk : BKey S) :
    Nat × List (BKey S × Nat) :=
  match bornKeys.find? (fun p => p.1 == bk) with
  | some (_, idx) => (idx, bornKeys)
  | none => (bornKeys.length, (bk, bornKeys.length) :: bornKeys)

@[expose] def evalAuthM5AllSlotsRecvSchedule {S : Setup} (P : Primitives)
    (aSt : AuthM5AllSlotsState S) (p : PreparedAuthM5Recv S) :
    ProbComp (AuthM5RecvScheduleRes S × List Bytes × List (BKey S × Nat) × List Nat × Bool) :=
  let mst := aSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          aSt.nonB2RootKeys, aSt.bornKeys, aSt.forgedSlots, false)
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            aSt.nonB2RootKeys, aSt.bornKeys, aSt.forgedSlots, false)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            aSt.nonB2RootKeys, aSt.bornKeys, aSt.forgedSlots, false)
    else
      let (slotIdx, bornKeys') := recordBKey aSt.bornKeys (.inl (s.sid, p.dhRatchet))
      evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun ((_, ck1_0), irc') =>
      let fB : Bool :=
        match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none => false
        | some (_, spqrSalt?) =>
          (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt).isSome
      let forged' := if fB then slotIdx :: aSt.forgedSlots else aSt.forgedSlots
      pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
        aSt.nonB2RootKeys, bornKeys', forged', fB)
  | none =>
    evalHkdfOrRo true P st.roCache p.secrets >>= fun (drKey, roCache') =>
    evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      if aSt.nonB2RootKeys.contains drKey.rootKey then
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          aSt.nonB2RootKeys, aSt.bornKeys, aSt.forgedSlots, false)
      else
        let (slotIdx, bornKeys') := recordBKey aSt.bornKeys (.inr (drKey.rootKey, p.dhRatchet))
        let fB : Bool :=
          match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => false
          | some (_, spqrSalt?) =>
            (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt).isSome
        let forged' := if fB then slotIdx :: aSt.forgedSlots else aSt.forgedSlots
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          aSt.nonB2RootKeys, bornKeys', forged', fB)
    else
      let nonB2' := drKey.rootKey :: aSt.nonB2RootKeys
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          nonB2', aSt.bornKeys, aSt.forgedSlots, false)
      | some (_pqrStB, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk p.ad p.msg.aeadCt with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', aSt.bornKeys, aSt.forgedSlots, false)
        | some pt =>
          pure ((some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', aSt.bornKeys, aSt.forgedSlots, false)

@[expose] def authM5AllSlotsStep (S : Setup) (P : Primitives) (q : AuthQuery S)
    (aSt : AuthM5AllSlotsState S) : ProbComp (AuthResponse × AuthM5AllSlotsState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, aSt)
    else
      prepareAuthM5SendPure false false P (.sendOPK u i) u bundle m0 m1 aSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, aSt)
      | some p =>
        finishUnifSendPure P p aSt.mst aSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { aSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, aSt)
    else
      prepareAuthM5SendPure false false P (.sendNoOPK u i) u bundle m0 m1 aSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, aSt)
      | some p =>
        finishUnifSendPure P p aSt.mst aSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { aSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure false P k j o msg aSt.mst with
    | none => pure (.noneResp, aSt)
    | some p =>
      evalAuthM5AllSlotsRecvSchedule P aSt p >>= fun (schedRes, nonB2', born', forged', fB) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
        forgedSlots := forged', forgedBNoHit := aSt.forgedBNoHit || fB })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure false P k j l msg aSt.mst with
    | none => pure (.noneResp, aSt)
    | some p =>
      evalAuthM5AllSlotsRecvSchedule P aSt p >>= fun (schedRes, nonB2', born', forged', fB) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
        forgedSlots := forged', forgedBNoHit := aSt.forgedBNoHit || fB })
  | .roRootQuery rk dh =>
    authM5Step .g4_fn false S P (.roRootQuery rk dh) aSt.mst >>= fun (resp, mst') =>
    pure (resp, { aSt with mst := mst', nonB2RootKeys := rk :: aSt.nonB2RootKeys })
  | q_other =>
    authM5Step .g4_fn false S P q_other aSt.mst >>= fun (resp, mst') =>
    pure (resp, { aSt with mst := mst' })

@[expose] def runAuthM5AllSlots (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (AuthM5AllSlotsState S) := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5AllSlotsState S) ProbComp) +
    (fun q => StateT.mk (authM5AllSlotsStep S P q))
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5AllSlotsState.empty S secb)
  return finalSt

/-- Unhalted per-slot tracking state on top of `G4_unifSend`. -/
structure AuthM5SlotTrackState (S : Setup) where
  mst           : AuthM5State S
  nonB2RootKeys : List Bytes := []
  bornKeys      : List (BKey S) := []
  targetKey?    : Option (BKey S) := none
  forgedSlot    : Bool := false

@[expose] def AuthM5SlotTrackState.empty (S : Setup) (secb : Bool) : AuthM5SlotTrackState S :=
  { mst := AuthM5State.empty S secb }

@[expose] def evalAuthM5SlotTrackRecvSchedule {S : Setup} (P : Primitives) (cSlot : Nat)
    (tSt : AuthM5SlotTrackState S) (p : PreparedAuthM5Recv S) :
    ProbComp (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) × Option (BKey S) × Bool) :=
  let mst := tSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          tSt.nonB2RootKeys, tSt.bornKeys, tSt.targetKey?, false)
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            tSt.nonB2RootKeys, tSt.bornKeys, tSt.targetKey?, false)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            tSt.nonB2RootKeys, tSt.bornKeys, tSt.targetKey?, false)
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      let (bornKeys', targetKey?') :=
        if tSt.bornKeys.contains bk then (tSt.bornKeys, tSt.targetKey?)
        else (bk :: tSt.bornKeys,
          if tSt.bornKeys.length == cSlot then some bk else tSt.targetKey?)
      evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun ((_, ck1_0), irc') =>
      let fS : Bool :=
        if targetKey?' == some bk then
          match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => false
          | some (_, spqrSalt?) =>
            (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt).isSome
        else false
      pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
        tSt.nonB2RootKeys, bornKeys', targetKey?', fS)
  | none =>
    evalHkdfOrRo true P st.roCache p.secrets >>= fun (drKey, roCache') =>
    evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      if tSt.nonB2RootKeys.contains drKey.rootKey then
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          tSt.nonB2RootKeys, tSt.bornKeys, tSt.targetKey?, false)
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        let (bornKeys', targetKey?') :=
          if tSt.bornKeys.contains bk then (tSt.bornKeys, tSt.targetKey?)
          else (bk :: tSt.bornKeys,
            if tSt.bornKeys.length == cSlot then some bk else tSt.targetKey?)
        let fS : Bool :=
          if targetKey?' == some bk then
            match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none => false
            | some (_, spqrSalt?) =>
              (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt).isSome
          else false
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          tSt.nonB2RootKeys, bornKeys', targetKey?', fS)
    else
      let nonB2' := drKey.rootKey :: tSt.nonB2RootKeys
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          nonB2', tSt.bornKeys, tSt.targetKey?, false)
      | some (_pqrStB, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk p.ad p.msg.aeadCt with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', tSt.bornKeys, tSt.targetKey?, false)
        | some pt =>
          pure ((some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', tSt.bornKeys, tSt.targetKey?, false)

@[expose] def authM5SlotTrackStep (S : Setup) (P : Primitives) (cSlot : Nat) (q : AuthQuery S)
    (tSt : AuthM5SlotTrackState S) : ProbComp (AuthResponse × AuthM5SlotTrackState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, tSt)
    else
      prepareAuthM5SendPure false false P (.sendOPK u i) u bundle m0 m1 tSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, tSt)
      | some p =>
        finishUnifSendPure P p tSt.mst tSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { tSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, tSt)
    else
      prepareAuthM5SendPure false false P (.sendNoOPK u i) u bundle m0 m1 tSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, tSt)
      | some p =>
        finishUnifSendPure P p tSt.mst tSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { tSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure false P k j o msg tSt.mst with
    | none => pure (.noneResp, tSt)
    | some p =>
      evalAuthM5SlotTrackRecvSchedule P cSlot tSt p >>= fun (schedRes, nonB2', born', tk', fS) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
        targetKey? := tk', forgedSlot := tSt.forgedSlot || fS })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure false P k j l msg tSt.mst with
    | none => pure (.noneResp, tSt)
    | some p =>
      evalAuthM5SlotTrackRecvSchedule P cSlot tSt p >>= fun (schedRes, nonB2', born', tk', fS) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
        targetKey? := tk', forgedSlot := tSt.forgedSlot || fS })
  | .roRootQuery rk dh =>
    authM5Step .g4_fn false S P (.roRootQuery rk dh) tSt.mst >>= fun (resp, mst') =>
    pure (resp, { tSt with mst := mst', nonB2RootKeys := rk :: tSt.nonB2RootKeys })
  | q_other =>
    authM5Step .g4_fn false S P q_other tSt.mst >>= fun (resp, mst') =>
    pure (resp, { tSt with mst := mst' })

@[expose] def runAuthM5SlotTrack (S : Setup) (P : Primitives) (A : AuthAdversary S)
    (cSlot : Nat) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SlotTrackState S) ProbComp) +
    (fun q => StateT.mk (authM5SlotTrackStep S P cSlot q))
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5SlotTrackState.empty S secb)
  return finalSt.forgedSlot

/-- Union-bound invariant on `AuthM5AllSlotsState`. -/
private def AllSlotsInv {S : Setup} (rem : Nat) (aSt : AuthM5AllSlotsState S) : Prop :=
  aSt.bornKeys.length + rem ≤ S.N_recv_tot ∧
  (∀ p ∈ aSt.bornKeys, p.2 < aSt.bornKeys.length) ∧
  (∀ bk1 i1 bk2 i2, (bk1, i1) ∈ aSt.bornKeys → (bk2, i2) ∈ aSt.bornKeys →
    (bk1 = bk2 ↔ i1 = i2)) ∧
  (∀ idx ∈ aSt.forgedSlots, idx < aSt.bornKeys.length) ∧
  (aSt.forgedBNoHit = true → ∃ idx ∈ aSt.forgedSlots, idx < S.N_recv_tot)

theorem recordBKey_spec {S : Setup} (born : List (BKey S × Nat)) (bk : BKey S)
    (hLt : ∀ p ∈ born, p.2 < born.length)
    (hBij : ∀ bk1 i1 bk2 i2, (bk1, i1) ∈ born → (bk2, i2) ∈ born → (bk1 = bk2 ↔ i1 = i2)) :
    let res := recordBKey born bk
    res.1 < res.2.length ∧
    (res.2.length = born.length ∨ res.2.length = born.length + 1) ∧
    (∀ p ∈ res.2, p.2 < res.2.length) ∧
    (∀ bk1 i1 bk2 i2, (bk1, i1) ∈ res.2 → (bk2, i2) ∈ res.2 → (bk1 = bk2 ↔ i1 = i2)) ∧
    (res.2.map Prod.fst = if (born.map Prod.fst).contains bk then born.map Prod.fst else bk :: born.map Prod.fst) ∧
    (∀ cSlot,
      (res.2.find? (fun p => p.2 == cSlot)).map Prod.fst =
        if (born.map Prod.fst).contains bk then (born.find? (fun p => p.2 == cSlot)).map Prod.fst
        else if born.length == cSlot then some bk
        else (born.find? (fun p => p.2 == cSlot)).map Prod.fst) ∧
    (∀ cSlot,
      (res.1 == cSlot) = ((res.2.find? (fun p => p.2 == cSlot)).map Prod.fst == some bk)) := by
  unfold recordBKey
  cases hF : born.find? (fun p => p.1 == bk) with
  | some pair =>
    rcases pair with ⟨bk0, idx0⟩
    have hMem : (bk0, idx0) ∈ born := List.mem_of_find?_eq_some hF
    have hSome := List.find?_some hF; dsimp only at hSome
    have hEqBk : bk0 = bk := beq_iff_eq.mp hSome
    subst hEqBk
    have hCont : (born.map Prod.fst).contains bk0 = true := by
      simp only [List.contains_iff_mem, List.mem_map]; exact ⟨(bk0, idx0), hMem, rfl⟩
    refine ⟨hLt _ hMem, Or.inl rfl, hLt, hBij, by dsimp only; simp only [hCont, ↓reduceIte],
      fun cSlot => by dsimp only; simp only [hCont, ↓reduceIte], fun cSlot => ?_⟩
    by_cases hC : idx0 = cSlot
    · subst hC
      have hFindIdx : born.find? (fun p => p.2 == idx0) = some (bk0, idx0) := by
        cases hG : born.find? (fun p => p.2 == idx0) with
        | none =>
          have := List.find?_eq_none.mp hG (bk0, idx0) hMem
          simp at this
        | some q =>
          have hqMem := List.mem_of_find?_eq_some hG
          have hqEq : q.2 = idx0 := by have hS := List.find?_some hG; exact beq_iff_eq.mp hS
          have hbkEq : q.1 = bk0 := (hBij q.1 q.2 bk0 idx0 hqMem hMem).mpr hqEq
          cases q; simp_all
      simp [hFindIdx]
    · have hNe : (idx0 == cSlot) = false := beq_false_of_ne hC
      rw [hNe]
      cases hG : born.find? (fun p => p.2 == cSlot) with
      | none => simp
      | some q =>
        have hqMem := List.mem_of_find?_eq_some hG
        have hqEq : q.2 = cSlot := by have hS := List.find?_some hG; exact beq_iff_eq.mp hS
        have hqNe : q.1 ≠ bk0 := fun h => hC ((hBij q.1 q.2 bk0 idx0 hqMem hMem).mp h |>.symm.trans hqEq)
        simp [hqNe]
  | none =>
    have hNotMem : ∀ p ∈ born, p.1 ≠ bk := fun p hp h => by
      have := List.find?_eq_none.mp hF p hp; simp [h] at this
    have hNotCont : (born.map Prod.fst).contains bk = false := by
      rw [Bool.eq_false_iff]; intro hc
      rw [List.contains_iff_mem, List.mem_map] at hc
      rcases hc with ⟨p, hp, rfl⟩; exact hNotMem p hp rfl
    refine ⟨by simp, Or.inr rfl, ?_, ?_, by dsimp only; simp only [hNotCont, Bool.false_eq_true, ↓reduceIte, List.map_cons], fun cSlot => ?_, fun cSlot => ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp
      · have := hLt p hp'; simp; omega
    · intro bk1 i1 bk2 i2 h1 h2
      rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
      · cases h1'; cases h2'; simp
      · cases h1'
        have hne1 : bk ≠ bk2 := (hNotMem _ h2').symm
        have hne2 : born.length ≠ i2 := Nat.ne_of_gt (hLt _ h2')
        simp [hne1, hne2]
      · cases h2'
        have hne1 : bk1 ≠ bk := hNotMem _ h1'
        have hne2 : i1 ≠ born.length := Nat.ne_of_lt (hLt _ h1')
        simp [hne1, hne2]
      · exact hBij bk1 i1 bk2 i2 h1' h2'
    · simp only [hNotCont, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      cases hEq : (born.length == cSlot) <;> simp
    · simp only [List.find?_cons]
      by_cases hC : born.length = cSlot
      · subst hC; simp
      · have hNe : (born.length == cSlot) = false := beq_false_of_ne hC
        simp only [hNe]
        cases hG : born.find? (fun p => p.2 == cSlot) with
        | none => simp
        | some q =>
          have hqMem := List.mem_of_find?_eq_some hG
          have hqNe : q.1 ≠ bk := hNotMem q hqMem
          simp [hqNe]

private theorem allSlots_proj_unif {S : Setup} (P : Primitives) (A : AuthAdversary S) :
    (runAuthM5AllSlots S P A >>= fun st => pure st.forgedBNoHit) = runAuthM5UnifSend S P A := by
  unfold runAuthM5AllSlots runAuthM5UnifSend
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun secb => ?_
  let proj : AuthM5AllSlotsState S → AuthM5UnifSendState S := fun st =>
    { mst := st.mst, nonB2RootKeys := st.nonB2RootKeys, forgedBNoHit := st.forgedBNoHit }
  have hRecv : ∀ (aSt : AuthM5AllSlotsState S) (p : PreparedAuthM5Recv S),
      (evalAuthM5UnifRecvSchedule P aSt.mst aSt.nonB2RootKeys p >>= fun r =>
        let (resp, mst') := p.tag.finishPure false P r.1
        let st' : AuthM5UnifSendState S :=
          { mst := mst', nonB2RootKeys := r.2.1, forgedBNoHit := aSt.forgedBNoHit || r.2.2 }
        pure (resp, st')) =
      Prod.map id proj <$>
        (evalAuthM5AllSlotsRecvSchedule P aSt p >>= fun r =>
          let (resp, mst') := p.tag.finishPure false P r.1
          let st' : AuthM5AllSlotsState S :=
            { mst := mst', nonB2RootKeys := r.2.1, bornKeys := r.2.2.1,
              forgedSlots := r.2.2.2.1, forgedBNoHit := aSt.forgedBNoHit || r.2.2.2.2 }
          pure (resp, st')) := by
    intro aSt p
    dsimp only [evalAuthM5AllSlotsRecvSchedule, evalAuthM5UnifRecvSchedule]
    cases p.matchedSess? with
    | some s =>
      dsimp only; cases p.sameEph
      · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc]
        refine bind_congr fun x => by simp [proj]
      · simp only [↓reduceIte]
        cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => simp [proj]
        | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> simp [proj]
    | none =>
      dsimp only; simp only [map_bind, bind_assoc]
      refine bind_congr fun dkp => bind_congr fun rkp => ?_
      cases p.isUncorruptedHonestSender
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases P.spqrInitRecv dkp.1.pqrKey p.msg.pqRatchetMsg with
        | none => simp [proj]
        | some sp => rcases sp with ⟨_, _⟩; dsimp only; cases P.aeadDec _ _ _ <;> simp [proj]
      · simp only [↓reduceIte]
        cases aSt.nonB2RootKeys.contains dkp.1.rootKey <;> simp [proj]
  have h := simulateQ_proj_inv_obs_m5
    (proj := proj) (Inv := fun _ => True)
    (impl1 := fun q => StateT.mk (authM5AllSlotsStep S P q))
    (impl2 := pqxdhAuthM5UnifSendImpl S P)
    (fun gq aSt _ => ⟨by
      simp only [pqxdhAuthM5UnifSendImpl, StateT.run_mk]
      cases gq with
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        unfold authM5AllSlotsStep authM5UnifSendStep; dsimp only [proj]
        split; · simp
        simp only [map_bind]
        refine bind_congr fun p? => ?_
        cases p? with
        | none => simp
        | some p => simp only [map_bind]; refine bind_congr fun r => by simp
      | recvOPK k j o msg =>
        unfold authM5AllSlotsStep authM5UnifSendStep; dsimp only [proj]
        cases prepareAuthM5RecvOPKPure false P k j o msg aSt.mst with
        | none => simp
        | some p => exact hRecv aSt p
      | recvNoOPK k j l msg =>
        unfold authM5AllSlotsStep authM5UnifSendStep; dsimp only [proj]
        cases prepareAuthM5RecvNoOPKPure false P k j l msg aSt.mst with
        | none => simp
        | some p => exact hRecv aSt p
      | roRootQuery rk dh =>
        unfold authM5AllSlotsStep authM5UnifSendStep; dsimp only [proj]
        simp only [map_bind]; refine bind_congr fun r => by simp
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | revealDhSecrets =>
        unfold authM5AllSlotsStep authM5UnifSendStep; dsimp only [proj]
        simp only [map_bind]; refine bind_congr fun r => by simp,
      fun _ _ => trivial⟩)
    A.run (AuthM5AllSlotsState.empty S secb) trivial
    (fun x => pure x.2.forgedBNoHit) (fun x => pure x.2.forgedBNoHit) (fun _ _ => rfl)
  exact h.symm

private theorem allSlots_proj_slotTrack {S : Setup} (P : Primitives) (A : AuthAdversary S)
    (cSlot : Nat) :
    (runAuthM5AllSlots S P A >>= fun st => pure (st.forgedSlots.contains cSlot)) =
      runAuthM5SlotTrack S P A cSlot := by
  unfold runAuthM5AllSlots runAuthM5SlotTrack
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun secb => ?_
  let proj : AuthM5AllSlotsState S → AuthM5SlotTrackState S := fun st =>
    { mst := st.mst, nonB2RootKeys := st.nonB2RootKeys,
      bornKeys := st.bornKeys.map Prod.fst,
      targetKey? := (st.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst,
      forgedSlot := st.forgedSlots.contains cSlot }
  let Inv : AuthM5AllSlotsState S → Prop := fun aSt =>
    (∀ p ∈ aSt.bornKeys, p.2 < aSt.bornKeys.length) ∧
    (∀ bk1 i1 bk2 i2, (bk1, i1) ∈ aSt.bornKeys → (bk2, i2) ∈ aSt.bornKeys → (bk1 = bk2 ↔ i1 = i2))
  have h := simulateQ_proj_inv_obs_m5
    (proj := proj) (Inv := Inv)
    (impl1 := fun q => StateT.mk (authM5AllSlotsStep S P q))
    (impl2 := fun q => StateT.mk (authM5SlotTrackStep S P cSlot q))
    (fun gq aSt hI => by
      rcases hI with ⟨hLt, hBij⟩
      have hRecStep : ∀ (bk : BKey S) (fB : Bool),
          let tk' := (if (aSt.bornKeys.map Prod.fst).contains bk then
              (aSt.bornKeys.map Prod.fst, (aSt.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst)
            else
              (bk :: aSt.bornKeys.map Prod.fst,
                if aSt.bornKeys.length == cSlot then some bk
                else (aSt.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst))
          tk'.1 = (recordBKey aSt.bornKeys bk).2.map Prod.fst ∧
          tk'.2 = ((recordBKey aSt.bornKeys bk).2.find? (fun p => p.2 == cSlot)).map Prod.fst ∧
          (aSt.forgedSlots.contains cSlot || (if tk'.2 == some bk then fB else false)) =
            (if fB = true then (recordBKey aSt.bornKeys bk).1 :: aSt.forgedSlots else aSt.forgedSlots).contains cSlot := by
        intro bk fB
        obtain ⟨_, _, _, _, hMap, hTk, hIdx⟩ := recordBKey_spec aSt.bornKeys bk hLt hBij
        have hBornEq : (if (aSt.bornKeys.map Prod.fst).contains bk then
              (aSt.bornKeys.map Prod.fst, (aSt.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst)
            else (bk :: aSt.bornKeys.map Prod.fst,
                if aSt.bornKeys.length == cSlot then some bk
                else (aSt.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst)).1 =
            (recordBKey aSt.bornKeys bk).2.map Prod.fst := by
          rw [hMap]; cases (aSt.bornKeys.map Prod.fst).contains bk <;> rfl
        have hTkEq : (if (aSt.bornKeys.map Prod.fst).contains bk then
              (aSt.bornKeys.map Prod.fst, (aSt.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst)
            else (bk :: aSt.bornKeys.map Prod.fst,
                if aSt.bornKeys.length == cSlot then some bk
                else (aSt.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst)).2 =
            ((recordBKey aSt.bornKeys bk).2.find? (fun p => p.2 == cSlot)).map Prod.fst := by
          rw [hTk cSlot]; cases (aSt.bornKeys.map Prod.fst).contains bk <;> rfl
        refine ⟨hBornEq, hTkEq, ?_⟩
        rw [hTkEq, ← hIdx cSlot]
        by_cases hEq : (recordBKey aSt.bornKeys bk).1 = cSlot
        · cases fB <;> simp [hEq]
        · have hNe1 : ((recordBKey aSt.bornKeys bk).1 == cSlot) = false := beq_false_of_ne hEq
          cases fB <;> simp [hNe1, Ne.symm hEq]
      have hStepRec : ∀ p : PreparedAuthM5Recv S,
          (evalAuthM5SlotTrackRecvSchedule P cSlot (proj aSt) p >>= fun r =>
            let (resp, mst') := p.tag.finishPure false P r.1
            pure (resp, ({
              mst := mst', nonB2RootKeys := r.2.1, bornKeys := r.2.2.1,
              targetKey? := r.2.2.2.1, forgedSlot := (proj aSt).forgedSlot || r.2.2.2.2 } : AuthM5SlotTrackState S))) =
          Prod.map id proj <$>
            (evalAuthM5AllSlotsRecvSchedule P aSt p >>= fun r =>
              let (resp, mst') := p.tag.finishPure false P r.1
              pure (resp, ({
                mst := mst', nonB2RootKeys := r.2.1, bornKeys := r.2.2.1,
                forgedSlots := r.2.2.2.1, forgedBNoHit := aSt.forgedBNoHit || r.2.2.2.2 } : AuthM5AllSlotsState S))) := by
        intro p
        dsimp only [evalAuthM5SlotTrackRecvSchedule, evalAuthM5AllSlotsRecvSchedule, proj]
        cases p.matchedSess? with
        | some s =>
          dsimp only; cases p.sameEph
          · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc]
            refine bind_congr fun x => ?_
            simp only [pure_bind, map_pure, Prod.map_apply, id_eq, List.length_map]
            congr 1; simp only [Prod.mk.injEq, AuthM5SlotTrackState.mk.injEq, true_and]
            exact hRecStep (.inl (s.sid, p.dhRatchet)) _
          · simp only [↓reduceIte]
            cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
            | none => simp
            | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> simp
        | none =>
          dsimp only; simp only [map_bind, bind_assoc]
          refine bind_congr fun dkp => bind_congr fun rkp => ?_
          cases p.isUncorruptedHonestSender
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases P.spqrInitRecv dkp.1.pqrKey p.msg.pqRatchetMsg with
            | none => simp
            | some sp => rcases sp with ⟨_, _⟩; dsimp only; cases P.aeadDec _ _ _ <;> simp
          · simp only [↓reduceIte]
            cases aSt.nonB2RootKeys.contains dkp.1.rootKey
            · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq, List.length_map]
              congr 1; simp only [Prod.mk.injEq, AuthM5SlotTrackState.mk.injEq, true_and]
              exact hRecStep (.inr (dkp.1.rootKey, p.dhRatchet)) _
            · simp
      have hSuppRec : ∀ p : PreparedAuthM5Recv S, ∀ r ∈ support (evalAuthM5AllSlotsRecvSchedule P aSt p),
          Inv { mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1, bornKeys := r.2.2.1,
                forgedSlots := r.2.2.2.1, forgedBNoHit := aSt.forgedBNoHit || r.2.2.2.2 } := by
        intro p r hr; unfold evalAuthM5AllSlotsRecvSchedule at hr; dsimp only at hr
        cases hM : p.matchedSess? with
        | some s =>
          rw [hM] at hr; dsimp only at hr; cases hSE : p.sameEph
          · rw [hSE] at hr
            simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
                Set.mem_singleton_iff] at hr
            rcases hr with ⟨_, _, rfl⟩
            have hR := recordBKey_spec aSt.bornKeys (.inl (s.sid, p.dhRatchet)) hLt hBij
            exact ⟨hR.2.2.1, hR.2.2.2.1⟩
          · rw [hSE] at hr; simp only [↓reduceIte] at hr
            cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
            | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLt, hBij⟩
            | some sp =>
              rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
              split at hr <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLt, hBij⟩)
        | none =>
          rw [hM] at hr; dsimp only at hr; simp only [MonadAttach.mem_support_bind] at hr
          rcases hr with ⟨dkp, _, rkp, _, hr⟩; cases hU : p.isUncorruptedHonestSender
          · rw [hU] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
            cases hSp : P.spqrInitRecv dkp.1.pqrKey p.msg.pqRatchetMsg with
            | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLt, hBij⟩
            | some sp =>
              rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
              cases hD : P.aeadDec _ _ _ <;>
                (rw [hD] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLt, hBij⟩)
          · rw [hU] at hr; simp only [↓reduceIte] at hr
            cases hC : aSt.nonB2RootKeys.contains dkp.1.rootKey
            · rw [hC] at hr; simp only [Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr
              have hR := recordBKey_spec aSt.bornKeys (.inr (dkp.1.rootKey, p.dhRatchet)) hLt hBij
              exact ⟨hR.2.2.1, hR.2.2.2.1⟩
            · rw [hC] at hr; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLt, hBij⟩
      simp only [StateT.run_mk]
      cases gq with
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        refine ⟨?_, fun x hx => ?_⟩
        · unfold authM5SlotTrackStep authM5AllSlotsStep; dsimp only [proj]
          split; · simp
          simp only [map_bind]; refine bind_congr fun p? => ?_
          cases p? with | none => simp | some _ => simp only [map_bind]; exact bind_congr fun _ => by simp
        · unfold authM5AllSlotsStep at hx; dsimp only at hx
          split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hLt, hBij⟩
          simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, _, hx⟩
          cases p? with
          | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hLt, hBij⟩
          | some _ => simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩; exact ⟨hLt, hBij⟩
      | recvOPK k j o msg =>
        refine ⟨?_, fun x hx => ?_⟩
        · unfold authM5SlotTrackStep authM5AllSlotsStep; dsimp only [proj]
          cases prepareAuthM5RecvOPKPure false P k j o msg aSt.mst with | none => simp | some p => exact hStepRec p
        · unfold authM5AllSlotsStep at hx; dsimp only at hx
          cases hP : prepareAuthM5RecvOPKPure false P k j o msg aSt.mst with
          | none => rw [hP] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hLt, hBij⟩
          | some p => rw [hP] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨r, hr, rfl⟩; exact hSuppRec p r hr
      | recvNoOPK k j l msg =>
        refine ⟨?_, fun x hx => ?_⟩
        · unfold authM5SlotTrackStep authM5AllSlotsStep; dsimp only [proj]
          cases prepareAuthM5RecvNoOPKPure false P k j l msg aSt.mst with | none => simp | some p => exact hStepRec p
        · unfold authM5AllSlotsStep at hx; dsimp only at hx
          cases hP : prepareAuthM5RecvNoOPKPure false P k j l msg aSt.mst with
          | none => rw [hP] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hLt, hBij⟩
          | some p => rw [hP] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨r, hr, rfl⟩; exact hSuppRec p r hr
      | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | revealDhSecrets =>
        refine ⟨by unfold authM5SlotTrackStep authM5AllSlotsStep; dsimp only [proj]; simp only [map_bind]; exact bind_congr fun _ => by simp,
          fun x hx => by
            unfold authM5AllSlotsStep at hx; dsimp only at hx
            simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
            rcases hx with ⟨_, _, rfl⟩; exact ⟨hLt, hBij⟩⟩)
    A.run (AuthM5AllSlotsState.empty S secb) ⟨by simp [AuthM5AllSlotsState.empty], by simp [AuthM5AllSlotsState.empty]⟩
    (fun x => pure (x.2.forgedSlots.contains cSlot)) (fun x => pure x.2.forgedSlot) (fun _ _ => rfl)
  exact h.symm

private theorem support_runAuthM5AllSlots_forged {S : Setup} (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ st ∈ support (runAuthM5AllSlots S P A.1),
      st.forgedBNoHit = true → ∃ idx < S.N_recv_tot, st.forgedSlots.contains idx = true := by
  have hMain : ∀ (oa : OracleComp (unifSpec + authSpec S) Bool) (k : Nat),
      OracleComp.IsQueryBoundP oa isAuthRecvQuery k →
      ∀ aSt : AuthM5AllSlotsState S, AllSlotsInv k aSt →
      ∀ x ∈ support ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5AllSlotsState S) ProbComp) +
          fun q => StateT.mk (authM5AllSlotsStep S P q)) oa).run aSt),
      AllSlotsInv 0 x.2 := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro k _ aSt ⟨hLen, h1, h2, h3, h4⟩ x hx
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx
      dsimp only; exact ⟨by omega, h1, h2, h3, h4⟩
    | query_bind q mx ih =>
      intro k hk aSt hI x hx
      rw [isQueryBoundP_query_bind_iff] at hk
      rcases hk with ⟨hFirst, hCont⟩
      rcases q with uq | gq
      · rw [simulateQ_run_query_inl_m5 (impl := (fun q => StateT.mk (authM5AllSlotsStep S P q) : QueryImpl (authSpec S) (StateT (AuthM5AllSlotsState S) ProbComp))),
          MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨u, _, hx⟩
        by_cases hp : isAuthRecvQuery (Sum.inl uq : (unifSpec + authSpec S).Domain)
        · exact False.elim hp
        · simp only [hp, ↓reduceIte] at hCont; exact ih u k (hCont u) aSt hI x hx
      · rw [simulateQ_run_query_inr_m5 (impl := (fun q => StateT.mk (authM5AllSlotsStep S P q) : QueryImpl (authSpec S) (StateT (AuthM5AllSlotsState S) ProbComp))),
          MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨y, hy, hx⟩; dsimp only [StateT.run_mk] at hy
        have hStepI : AllSlotsInv (if isAuthRecvQuery (.inr gq) then k - 1 else k) y.2 := by
          rcases hI with ⟨hLen, hLt, hBij, hFLt, hFImp⟩
          have hNoChg : ∀ (mst' : AuthM5State S) (nonB2' : List Bytes),
              AllSlotsInv (k - 1) {
                mst := mst', nonB2RootKeys := nonB2', bornKeys := aSt.bornKeys,
                forgedSlots := aSt.forgedSlots, forgedBNoHit := aSt.forgedBNoHit || false } :=
            fun _ _ => ⟨by dsimp only; omega, hLt, hBij, hFLt, by simpa using hFImp⟩
          have hRecInv : ∀ (mst' : AuthM5State S) (nonB2' : List Bytes) (bk : BKey S) (fB : Bool), 0 < k →
              AllSlotsInv (k - 1) {
                mst := mst', nonB2RootKeys := nonB2',
                bornKeys := (recordBKey aSt.bornKeys bk).2,
                forgedSlots := if fB then (recordBKey aSt.bornKeys bk).1 :: aSt.forgedSlots else aSt.forgedSlots,
                forgedBNoHit := aSt.forgedBNoHit || fB } := by
            intro mst' nonB2' bk fB hkPos
            obtain ⟨hIdxLt, hLenEq, hLt', hBij', _, _, _⟩ := recordBKey_spec aSt.bornKeys bk hLt hBij
            have hLen' : (recordBKey aSt.bornKeys bk).2.length + (k - 1) ≤ S.N_recv_tot := by
              rcases hLenEq with h | h <;> omega
            refine ⟨hLen', hLt', hBij', ?_, ?_⟩
            · intro idx hIdx; dsimp only at hIdx
              cases hFB : fB
              · rw [hFB] at hIdx; simp only [Bool.false_eq_true, ↓reduceIte] at hIdx
                dsimp only; have := hFLt idx hIdx; rcases hLenEq with h | h <;> omega
              · rw [hFB] at hIdx; simp only [↓reduceIte] at hIdx
                dsimp only
                rcases List.mem_cons.mp hIdx with rfl | hIdx'
                · exact hIdxLt
                · have := hFLt idx hIdx'; rcases hLenEq with h | h <;> omega
            · intro hOr; dsimp only at hOr
              rcases Bool.or_eq_true_iff.mp hOr with hOld | hNew
              · rcases hFImp hOld with ⟨idx, hMem, hL⟩
                refine ⟨idx, ?_, hL⟩; dsimp only
                cases fB <;> simp [hMem]
              · dsimp only; simp only [hNew, ↓reduceIte]; exact ⟨_, List.mem_cons_self .., by omega⟩
          have hRecvCase : ∀ p : PreparedAuthM5Recv S, 0 < k →
              ∀ r ∈ support (evalAuthM5AllSlotsRecvSchedule P aSt p),
                AllSlotsInv (k - 1)
                  { mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1,
                    bornKeys := r.2.2.1, forgedSlots := r.2.2.2.1,
                    forgedBNoHit := aSt.forgedBNoHit || r.2.2.2.2 } := by
            intro p hkPos r hr; unfold evalAuthM5AllSlotsRecvSchedule at hr; dsimp only at hr
            cases hM : p.matchedSess? with
            | some s =>
              rw [hM] at hr; dsimp only at hr; cases hSE : p.sameEph
              · rw [hSE] at hr
                simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
                    Set.mem_singleton_iff] at hr
                rcases hr with ⟨_, _, rfl⟩; exact hRecInv _ _ (.inl (s.sid, p.dhRatchet)) _ hkPos
              · rw [hSE] at hr; simp only [↓reduceIte] at hr
                cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
                | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hNoChg _ _
                | some sp => rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
                             split at hr <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hNoChg _ _)
            | none =>
              rw [hM] at hr; dsimp only at hr; simp only [MonadAttach.mem_support_bind] at hr
              rcases hr with ⟨dkp, _, rkp, _, hr⟩; cases hU : p.isUncorruptedHonestSender
              · rw [hU] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
                cases hSp : P.spqrInitRecv dkp.1.pqrKey p.msg.pqRatchetMsg with
                | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hNoChg _ _
                | some sp => rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
                             cases hD : P.aeadDec _ _ _ <;> (rw [hD] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hNoChg _ _)
              · rw [hU] at hr; simp only [↓reduceIte] at hr
                cases hC : aSt.nonB2RootKeys.contains dkp.1.rootKey
                · rw [hC] at hr; simp only [Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr
                  exact hRecInv _ _ (.inr (dkp.1.rootKey, p.dhRatchet)) _ hkPos
                · rw [hC] at hr
                  simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hr
                  subst hr
                  exact hNoChg _ _
          cases gq with
          | recvOPK k' j' o' msg' =>
            have hkPos : 0 < k := hFirst.elim (fun h => False.elim (h trivial)) id
            simp only [isAuthRecvQuery, ↓reduceIte]; unfold authM5AllSlotsStep at hy; dsimp only at hy
            cases hP : prepareAuthM5RecvOPKPure false P k' j' o' msg' aSt.mst with
            | none => rw [hP] at hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨by dsimp only; omega, hLt, hBij, hFLt, hFImp⟩
            | some p => rw [hP] at hy; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy; rcases hy with ⟨r, hr, rfl⟩; exact hRecvCase p hkPos r hr
          | recvNoOPK k' j' l' msg' =>
            have hkPos : 0 < k := hFirst.elim (fun h => False.elim (h trivial)) id
            simp only [isAuthRecvQuery, ↓reduceIte]; unfold authM5AllSlotsStep at hy; dsimp only at hy
            cases hP : prepareAuthM5RecvNoOPKPure false P k' j' l' msg' aSt.mst with
            | none => rw [hP] at hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨by dsimp only; omega, hLt, hBij, hFLt, hFImp⟩
            | some p => rw [hP] at hy; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy; rcases hy with ⟨r, hr, rfl⟩; exact hRecvCase p hkPos r hr
          | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
            simp only [isAuthRecvQuery, ↓reduceIte]; unfold authM5AllSlotsStep at hy; dsimp only at hy
            split at hy; · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨hLen, hLt, hBij,
                hFLt, hFImp⟩
            simp only [MonadAttach.mem_support_bind] at hy; rcases hy with ⟨p?, _, hy⟩
            cases p? with
            | none => simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨hLen, hLt, hBij, hFLt, hFImp⟩
            | some _ => simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy; rcases hy with ⟨_, _, rfl⟩; exact ⟨hLen, hLt, hBij, hFLt, hFImp⟩
          | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
          | roQuery _ | revealDhSecrets =>
            simp only [isAuthRecvQuery, ↓reduceIte]; unfold authM5AllSlotsStep at hy; dsimp only at hy
            simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
            rcases hy with ⟨_, _, rfl⟩; exact ⟨hLen, hLt, hBij, hFLt, hFImp⟩
        exact ih y.1 (if isAuthRecvQuery (.inr gq) then k - 1 else k) (hCont y.1) y.2 hStepI x hx
  intro st hst hForged
  unfold runAuthM5AllSlots at hst
  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hst
  rcases hst with ⟨secb, _, res, hRes, rfl⟩
  have hInv0 := hMain A.1.run S.N_recv_tot A.2.2.2.1 (AuthM5AllSlotsState.empty S secb)
    ⟨by simp [AuthM5AllSlotsState.empty], by simp [AuthM5AllSlotsState.empty],
     by simp [AuthM5AllSlotsState.empty], by simp [AuthM5AllSlotsState.empty],
     by simp [AuthM5AllSlotsState.empty]⟩ res hRes
  rcases hInv0.2.2.2.2 hForged with ⟨idx, hMem, hLt⟩
  exact ⟨idx, hLt, List.contains_iff_mem.mpr hMem⟩

/-- Union bound over the `≤ S.N_recv_tot` Branch-B birth slots. -/
theorem prob_unifSend_le_sum_slotTrack (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (𝒟[runAuthM5UnifSend S P A.1] {true}).toReal ≤
      ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotTrack S P A.1 cSlot] {true}).toReal := by
  have hL : (𝒟[runAuthM5UnifSend S P A.1] {true}) =
      𝒟[runAuthM5AllSlots S P A.1 >>= fun st => pure st.forgedBNoHit] {true} := by
    rw [allSlots_proj_unif]
  have hR : ∀ cSlot, 𝒟[runAuthM5SlotTrack S P A.1 cSlot] {true} =
      𝒟[runAuthM5AllSlots S P A.1 >>= fun st => pure (st.forgedSlots.contains cSlot)] {true} := fun cSlot => by
    rw [allSlots_proj_slotTrack]
  have hENN : 𝒟[runAuthM5UnifSend S P A.1] {true} ≤
      ∑ cSlot ∈ Finset.range S.N_recv_tot, 𝒟[runAuthM5SlotTrack S P A.1 cSlot] {true} := by
    rw [hL]; simp_rw [hR, evalDist_bind_true_eq_probExpect]
    rw [← probExpect_finset_sum]
    refine probExpect_mono_of_support (runAuthM5AllSlots S P A.1) _ _ (fun st hst => ?_)
    cases hF : st.forgedBNoHit
    · simp
    · simp only [evalDist_pure]
      rcases support_runAuthM5AllSlots_forged P b A st hst hF with ⟨idx, hLt, hCont⟩
      have hMem : idx ∈ Finset.range S.N_recv_tot := Finset.mem_range.mpr hLt
      calc (Measure.dirac true) {true}
          = (𝒟[(pure (st.forgedSlots.contains idx) : ProbComp Bool)] {true}) := by rw [hCont, evalDist_pure]
        _ ≤ ∑ cSlot ∈ Finset.range S.N_recv_tot,
              𝒟[(pure (st.forgedSlots.contains cSlot) : ProbComp Bool)] {true} :=
            Finset.single_le_sum
              (f := fun cSlot => 𝒟[(pure (st.forgedSlots.contains cSlot) : ProbComp Bool)] {true})
              (fun _ _ => bot_le) hMem
  have hSumTop : (∑ cSlot ∈ Finset.range S.N_recv_tot,
      𝒟[runAuthM5SlotTrack S P A.1 cSlot] {true}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top _ _)
  exact (ENNReal.toReal_mono hSumTop hENN).trans_eq
    (ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _))

/-! ## Section 4: Halt-on-kill slot game (`runAuthM5SlotHalt`) and exact equivalences -/

/-- Target-slot key schedule for `runAuthM5SlotHalt`. -/
inductive SlotTargetMode where
  | sampleMkSeed (D : ProbComp Bytes)
  | eagerMkSeed (ms : Bytes)
  | idealMk

/-- State for the halt-on-kill single-slot Branch-B game (`runAuthM5SlotHalt`). -/
structure AuthM5SlotState (S : Setup) where
  mst           : AuthM5State S
  nonB2RootKeys : List Bytes := []
  bornKeys      : List (BKey S) := []
  targetKey?    : Option (BKey S) := none
  targetMkSeed? : Option Bytes := none
  targetMkCache : List (List.Vector UInt8 32 × MessageKeys) := []
  halted        : Bool := false
  forgedSlot    : Bool := false

@[expose] def AuthM5SlotState.empty (S : Setup) (secb : Bool) : AuthM5SlotState S :=
  { mst := AuthM5State.empty S secb }

/-- Evaluates target-slot AEAD forgery under `mode` given `spqrInitRecv` result. -/
@[expose] def evalSlotTargetForged {S : Setup} (P : Primitives) (mode : SlotTargetMode)
    (drKey : DRKey) (p : PreparedAuthM5Recv S)
    (mkSeed? : Option Bytes) (mkCache : List (List.Vector UInt8 32 × MessageKeys)) :
    ProbComp (Bool × List (List.Vector UInt8 32 × MessageKeys)) :=
  match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
  | none => pure (false, mkCache)
  | some (_, spqrSalt?) =>
    match mode with
    | .idealMk =>
      evalTargetMkCache mkCache (effectiveHkdfSaltBytes spqrSalt?) >>= fun (mk, mkCache') =>
      pure ((P.aeadDec mk p.ad p.msg.aeadCt).isSome, mkCache')
    | .sampleMkSeed _ | .eagerMkSeed _ =>
      let mk := P.deriveMsgKeys (mkSeed?.getD []) spqrSalt?
      pure ((P.aeadDec mk p.ad p.msg.aeadCt).isSome, mkCache)

/-- Samples (or injects) the target slot's `mkSeed?` at the moment slot `cSlot` is born. -/
@[expose] def sampleSlotBirthMkSeed (mode : SlotTargetMode) : ProbComp (Option Bytes) :=
  match mode with
  | .sampleMkSeed D => D >>= fun ms => pure (some ms)
  | .eagerMkSeed ms => pure (some ms)
  | .idealMk => pure none

/-- Receive schedule for `AuthM5SlotState` (assumes `sSt.halted = false`). Returns `Sum.inl ()` on
    a Branch-B2 corrupted-sender kill event, or `Sum.inr (schedRes, sSt')` otherwise. -/
@[expose] def evalAuthM5SlotHaltRecvSchedule {S : Setup} (P : Primitives)
    (mode : SlotTargetMode) (cSlot : Nat)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    ProbComp (Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) ×
      Option (BKey S) × Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool)) :=
  let mst := sSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure (some ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        else
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      if sSt.bornKeys.contains bk then
        if sSt.targetKey? == some bk then
          evalSlotTargetForged P mode drKey p sSt.targetMkSeed? sSt.targetMkCache >>= fun (fS, mkCache') =>
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, mkCache', fS))
        else
          evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun (_, irc') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      else
        let bornKeys' := bk :: sSt.bornKeys
        if sSt.bornKeys.length == cSlot then
          sampleBytes32 >>= fun r =>
          sampleSlotBirthMkSeed mode >>= fun mkSeed?' =>
          let irc' := ((s.sid, p.dhRatchet), (r, [])) :: mst.idealRootCache
          evalSlotTargetForged P mode drKey p mkSeed?' sSt.targetMkCache >>= fun (fS, mkCache') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, bornKeys', some bk, mkSeed?', mkCache', fS))
        else
          evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun (_, irc') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
  | none =>
    evalHkdfOrRo true P st.roCache p.secrets >>= fun (drKey, roCache') =>
    if p.isUncorruptedHonestSender then
      if sSt.nonB2RootKeys.contains drKey.rootKey then
        evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun (_, rootRoCache') =>
        pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        if sSt.bornKeys.contains bk then
          if sSt.targetKey? == some bk then
            evalSlotTargetForged P mode drKey p sSt.targetMkSeed? sSt.targetMkCache >>= fun (fS, mkCache') =>
            pure (some ((none, roCache', st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, mkCache', fS))
          else
            evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun (_, rootRoCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        else
          let bornKeys' := bk :: sSt.bornKeys
          if sSt.bornKeys.length == cSlot then
            sampleBytes32 >>= fun r =>
            sampleSlotBirthMkSeed mode >>= fun mkSeed?' =>
            let rootRoCache' := ((drKey.rootKey, p.dhRatchet), (r, [])) :: st.rootRoCache
            evalSlotTargetForged P mode drKey p mkSeed?' sSt.targetMkCache >>= fun (fS, mkCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, bornKeys', some bk, mkSeed?', mkCache', fS))
          else
            evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun (_, rootRoCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    else
      if isTargetB2RootKey sSt.targetKey? drKey.rootKey then
        pure none
      else
        evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
        let nonB2' := drKey.rootKey :: sSt.nonB2RootKeys
        let mkSeed := P.chainKdfSeed ck1_0
        let ck1_1 := P.chainKdfNext ck1_0
        match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none =>
          pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        | some (_pqrStB, spqrSalt?) =>
          let mk := P.deriveMsgKeys mkSeed spqrSalt?
          match P.aeadDec mk p.ad p.msg.aeadCt with
          | none =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
          | some pt =>
            pure (some ((some (drKey, rk1, ck1_1, pt),
              roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))

@[expose] def authM5SlotHaltStep (mode : SlotTargetMode) (S : Setup) (P : Primitives)
    (cSlot : Nat) (q : AuthQuery S) (sSt : AuthM5SlotState S) :
    ProbComp (AuthResponse × AuthM5SlotState S) :=
  if sSt.halted then pure (.noneResp, sSt)
  else match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, sSt)
    else
      prepareAuthM5SendPure false false P (.sendOPK u i) u bundle m0 m1 sSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
          pure (.noneResp, { sSt with halted := true })
        else
          finishUnifSendPure P p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
          pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, sSt)
    else
      prepareAuthM5SendPure false false P (.sendNoOPK u i) u bundle m0 m1 sSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
          pure (.noneResp, { sSt with halted := true })
        else
          finishUnifSendPure P p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
          pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure false P k j o msg sSt.mst with
    | none => pure (.noneResp, sSt)
    | some p =>
      evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p >>= fun res? =>
      match res? with
      | none => pure (.noneResp, { sSt with halted := true })
      | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
        let (resp, mst') := p.tag.finishPure false P schedRes
        pure (resp, {
          mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
          targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
          halted := false, forgedSlot := sSt.forgedSlot || fS })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure false P k j l msg sSt.mst with
    | none => pure (.noneResp, sSt)
    | some p =>
      evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p >>= fun res? =>
      match res? with
      | none => pure (.noneResp, { sSt with halted := true })
      | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
        let (resp, mst') := p.tag.finishPure false P schedRes
        pure (resp, {
          mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
          targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
          halted := false, forgedSlot := sSt.forgedSlot || fS })
  | .roRootQuery rk dh =>
    if isTargetB2RootKey sSt.targetKey? rk then
      pure (.noneResp, { sSt with halted := true })
    else
      authM5Step .g4_fn false S P (.roRootQuery rk dh) sSt.mst >>= fun (resp, mst') =>
      pure (resp, { sSt with mst := mst', nonB2RootKeys := rk :: sSt.nonB2RootKeys })
  | q_other =>
    authM5Step .g4_fn false S P q_other sSt.mst >>= fun (resp, mst') =>
    pure (resp, { sSt with mst := mst' })

@[expose] def runAuthM5SlotHalt (mode : SlotTargetMode) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (cSlot : Nat) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SlotState S) ProbComp) +
    (fun q => StateT.mk (authM5SlotHaltStep mode S P cSlot q))
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5SlotState.empty S secb)
  return finalSt.forgedSlot

/-- Distribution of `P.chainKdfSeed ck` for uniform 32-byte `ck`. -/
@[expose] def realCkSeedDist (P : Primitives) : ProbComp Bytes :=
  sampleBytes32 >>= fun ck => pure (P.chainKdfSeed ck)

/-- Sanitizes the target key's `ck1_0` field to `[]` in `idealRootCache` (B1) or `rootRoCache` (B2). -/
@[expose] def eraseTargetCkCache {α : Type} [BEq α] (k0 : α)
    (cache : List (α × (Bytes × Bytes))) : List (α × (Bytes × Bytes)) :=
  cache.map (fun (k, (r, c)) => if k == k0 then (k, (r, [])) else (k, (r, c)))

@[expose] def eraseTargetCkM5 {S : Setup} (tk? : Option (BKey S)) (mst : AuthM5State S) :
    AuthM5State S :=
  match tk? with
  | none => mst
  | some (.inl k1) => { mst with idealRootCache := eraseTargetCkCache k1 mst.idealRootCache }
  | some (.inr k2) =>
    { mst with hyb := { mst.hyb with base := { mst.hyb.base with
        rootRoCache := eraseTargetCkCache k2 mst.hyb.base.rootRoCache } } }

@[expose] def eraseTargetCkHyb {S : Setup} (tk? : Option (BKey S)) (h : AuthHybridState S) :
    AuthHybridState S :=
  match tk? with
  | some (.inr k2) =>
    { h with base := { h.base with rootRoCache := eraseTargetCkCache k2 h.base.rootRoCache } }
  | _ => h

@[expose] def eraseTargetCkRes {S : Setup} (tk? : Option (BKey S)) (res : AuthM5RecvScheduleRes S) :
    AuthM5RecvScheduleRes S :=
  (res.1, res.2.1,
    (match tk? with | some (.inr k2) => eraseTargetCkCache k2 res.2.2.1 | _ => res.2.2.1),
    (match tk? with | some (.inl k1) => eraseTargetCkCache k1 res.2.2.2.1 | _ => res.2.2.2.1),
    res.2.2.2.2)

theorem find?_eraseTargetCkCache_ne {α : Type} [BEq α] [LawfulBEq α]
    (k0 k : α) (hne : k ≠ k0) (cache : List (α × (Bytes × Bytes))) :
    (eraseTargetCkCache k0 cache).find? (fun (x, _) => x == k) =
      cache.find? (fun (x, _) => x == k) := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', r, c⟩
    simp only [eraseTargetCkCache, List.map_cons]
    by_cases h1 : k' = k0
    · subst h1
      have hNe' : (k' == k) = false := beq_false_of_ne hne.symm
      simp only [beq_self_eq_true, ↓reduceIte, List.find?_cons, hNe']
      exact ih
    · have h1f : (k' == k0) = false := beq_false_of_ne h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      cases hEq : (k' == k)
      · exact ih
      · rfl

theorem find?_eraseTargetCkCache_isSome {α : Type} [BEq α] [LawfulBEq α]
    (k0 k : α) (cache : List (α × (Bytes × Bytes))) :
    ((eraseTargetCkCache k0 cache).find? (fun (x, _) => x == k)).isSome =
      (cache.find? (fun (x, _) => x == k)).isSome := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', r, c⟩
    simp only [eraseTargetCkCache, List.map_cons]
    by_cases h1 : k' = k0
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte, List.find?_cons]
      cases hEq : (k' == k)
      · exact ih
      · rfl
    · have h1f : (k' == k0) = false := beq_false_of_ne h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      cases hEq : (k' == k)
      · exact ih
      · rfl

theorem eraseTargetCkCache_eq_of_find?_none {α : Type} [BEq α] [LawfulBEq α]
    (k0 : α) (cache : List (α × (Bytes × Bytes)))
    (hNone : cache.find? (fun (x, _) => x == k0) = none) :
    eraseTargetCkCache k0 cache = cache := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', r, c⟩
    simp only [List.find?_cons] at hNone
    cases hEq : (k' == k0)
    · rw [hEq] at hNone
      simp only [eraseTargetCkCache, List.map_cons, hEq, Bool.false_eq_true, ↓reduceIte]
      exact congrArg _ (ih hNone)
    · rw [hEq] at hNone; cases hNone

theorem eraseTargetCkCache_cons_ne {α : Type} [BEq α] [LawfulBEq α]
    (k0 k : α) (hne : k ≠ k0) (v : Bytes × Bytes) (cache : List (α × (Bytes × Bytes))) :
    eraseTargetCkCache k0 ((k, v) :: cache) = (k, v) :: eraseTargetCkCache k0 cache := by
  have hF : (k == k0) = false := beq_false_of_ne hne
  simp [eraseTargetCkCache, hF]

theorem evalIdealRootCache_erase_ne {S : Setup} (tk? : Option (BKey S))
    (sid : SessionId S) (dh : Bytes) (hNe : tk? ≠ some (.inl (sid, dh)))
    (mst : AuthM5State S) :
    evalIdealRootCache (eraseTargetCkM5 tk? mst).idealRootCache sid dh =
      Prod.map id (fun irc' => (eraseTargetCkM5 tk? { mst with idealRootCache := irc' }).idealRootCache) <$>
        evalIdealRootCache mst.idealRootCache sid dh := by
  have hId : Prod.map (id : Bytes × Bytes → Bytes × Bytes)
      (fun x : List ((SessionId S × Bytes) × Bytes × Bytes) => x) = id := by
    funext ⟨_, _⟩; rfl
  cases tk? with
  | none => dsimp only [eraseTargetCkM5]; rw [hId, id_map]
  | some bk =>
    cases bk with
    | inr _ => dsimp only [eraseTargetCkM5]; rw [hId, id_map]
    | inl k1 =>
      have hKNe : (sid, dh) ≠ k1 := fun h => hNe (by rw [h])
      simp only [eraseTargetCkM5, evalIdealRootCache, find?_eraseTargetCkCache_ne k1 (sid, dh) hKNe]
      cases mst.idealRootCache.find? (fun (k, _) => k == (sid, dh)) with
      | some p => simp
      | none =>
        simp only [map_bind]
        refine bind_congr fun r => bind_congr fun c => ?_
        simp [eraseTargetCkCache_cons_ne k1 (sid, dh) hKNe]

theorem evalRootKdfOrRo_erase_ne {S : Setup} (P : Primitives) (tk? : Option (BKey S))
    (rk dh : Bytes) (hNe : tk? ≠ some (.inr (rk, dh)))
    (mst : AuthM5State S) :
    evalRootKdfOrRo true P (eraseTargetCkM5 tk? mst).hyb.base.rootRoCache rk dh =
      Prod.map id (fun rrc' => (eraseTargetCkM5 tk?
        { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := rrc' } } }).hyb.base.rootRoCache) <$>
        evalRootKdfOrRo true P mst.hyb.base.rootRoCache rk dh := by
  have hId : Prod.map (id : Bytes × Bytes → Bytes × Bytes)
      (fun x : List ((Bytes × Bytes) × Bytes × Bytes) => x) = id := by
    funext ⟨_, _⟩; rfl
  cases tk? with
  | none => dsimp only [eraseTargetCkM5]; rw [hId, id_map]
  | some bk =>
    cases bk with
    | inl _ => dsimp only [eraseTargetCkM5]; rw [hId, id_map]
    | inr k2 =>
      have hKNe : (rk, dh) ≠ k2 := fun h => hNe (by rw [h])
      simp only [eraseTargetCkM5, evalRootKdfOrRo, find?_eraseTargetCkCache_ne k2 (rk, dh) hKNe,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases mst.hyb.base.rootRoCache.find? (fun (k, _) => k == (rk, dh)) with
      | some p => simp
      | none =>
        simp only [map_bind]
        refine bind_congr fun r => bind_congr fun c => ?_
        simp [eraseTargetCkCache_cons_ne k2 (rk, dh) hKNe]

theorem eraseTargetCkCache_cons_eq {α : Type} [BEq α] [LawfulBEq α]
    (k0 : α) (r c : Bytes) (cache : List (α × (Bytes × Bytes))) :
    eraseTargetCkCache k0 ((k0, (r, c)) :: cache) = (k0, (r, [])) :: eraseTargetCkCache k0 cache := by
  simp [eraseTargetCkCache]

theorem evalRootKdfOrRo_true_find?_ne (P : Primitives)
    (rrc : List ((Bytes × Bytes) × Bytes × Bytes)) (rk0 dh0 rk dh : Bytes)
    (hNe : (rk0, dh0) ≠ (rk, dh))
    (rkp : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes))
    (hrkp : rkp ∈ support (evalRootKdfOrRo true P rrc rk0 dh0)) :
    rkp.2.find? (fun (k, _) => k == (rk, dh)) = rrc.find? (fun (k, _) => k == (rk, dh)) := by
  unfold evalRootKdfOrRo at hrkp
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrkp
  cases hF0 : rrc.find? (fun (k, _) => k == (rk0, dh0)) with
  | some _ =>
    rw [hF0] at hrkp; simp only [support_pure, Set.mem_singleton_iff] at hrkp
    rw [hrkp]
  | none =>
    rw [hF0] at hrkp
    rw [MonadAttach.mem_support_bind] at hrkp; rcases hrkp with ⟨r, _, hrkp⟩
    rw [MonadAttach.mem_support_bind] at hrkp; rcases hrkp with ⟨c, _, hrkp⟩
    simp only [support_pure, Set.mem_singleton_iff] at hrkp
    rw [hrkp]
    have hPNe : ((rk0, dh0) == (rk, dh)) = false := beq_false_of_ne hNe
    simp only [List.find?_cons, hPNe]

theorem evalRootKdfOrRo_true_none_cons (P : Primitives)
    (rrc : List ((Bytes × Bytes) × Bytes × Bytes)) (rk0 dh0 : Bytes)
    (hNone : rrc.find? (fun (k, _) => k == (rk0, dh0)) = none)
    (rkp : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes))
    (hrkp : rkp ∈ support (evalRootKdfOrRo true P rrc rk0 dh0)) :
    rkp.2 = ((rk0, dh0), rkp.1) :: rrc := by
  unfold evalRootKdfOrRo at hrkp
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNone] at hrkp
  rw [MonadAttach.mem_support_bind] at hrkp; rcases hrkp with ⟨r, _, hrkp⟩
  rw [MonadAttach.mem_support_bind] at hrkp; rcases hrkp with ⟨c, _, hrkp⟩
  simp only [support_pure, Set.mem_singleton_iff] at hrkp
  rw [hrkp]

theorem eraseTargetCkM5_base_fields {S : Setup} (tk? : Option (BKey S)) (mst : AuthM5State S) :
    (eraseTargetCkM5 tk? mst).hyb.base.principals = mst.hyb.base.principals ∧
    (eraseTargetCkM5 tk? mst).hyb.base.spkBundles = mst.hyb.base.spkBundles ∧
    (eraseTargetCkM5 tk? mst).hyb.base.opkEntries = mst.hyb.base.opkEntries ∧
    (eraseTargetCkM5 tk? mst).hyb.base.advKeys = mst.hyb.base.advKeys ∧
    (eraseTargetCkM5 tk? mst).hyb.base.usedSendSessions = mst.hyb.base.usedSendSessions ∧
    (eraseTargetCkM5 tk? mst).hyb.base.usedRecvOPK = mst.hyb.base.usedRecvOPK ∧
    (eraseTargetCkM5 tk? mst).hyb.base.usedRecvNoOPK = mst.hyb.base.usedRecvNoOPK ∧
    (eraseTargetCkM5 tk? mst).hyb.base.seenKyberBaseKeys = mst.hyb.base.seenKyberBaseKeys ∧
    (eraseTargetCkM5 tk? mst).hyb.base.roCache = mst.hyb.base.roCache ∧
    (eraseTargetCkM5 tk? mst).hyb.idealSessions = mst.hyb.idealSessions ∧
    (eraseTargetCkM5 tk? mst).mkSaltCache = mst.mkSaltCache := by
  cases tk? with
  | none => simp [eraseTargetCkM5]
  | some bk => cases bk <;> simp [eraseTargetCkM5]

theorem prepareAuthM5RecvOPKPure_erase {S : Setup} (P : Primitives)
    (tk? : Option (BKey S)) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (msg : PreKeyMsg) (mst : AuthM5State S) :
    prepareAuthM5RecvOPKPure false P k j o msg (eraseTargetCkM5 tk? mst) =
      (prepareAuthM5RecvOPKPure false P k j o msg mst).map (fun p =>
        { p with hstDec := eraseTargetCkHyb tk? p.hstDec,
                 tag := p.tag.mapHst (eraseTargetCkHyb tk?) }) := by
  cases tk? with
  | none =>
    simp only [eraseTargetCkHyb, eraseTargetCkM5]
    cases prepareAuthM5RecvOPKPure false P k j o msg mst with
    | none => rfl
    | some p => cases p; rename_i tag; cases tag <;> rfl
  | some bk =>
    cases bk with
    | inl k1 =>
      simp only [eraseTargetCkHyb, eraseTargetCkM5]
      unfold prepareAuthM5RecvOPKPure; dsimp only
      repeat (first | rfl | split)
    | inr k2 =>
      simp only [eraseTargetCkHyb, eraseTargetCkM5]
      unfold prepareAuthM5RecvOPKPure; dsimp only
      repeat (first | rfl | split)

theorem prepareAuthM5RecvNoOPKPure_erase {S : Setup} (P : Primitives)
    (tk? : Option (BKey S)) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (msg : PreKeyMsg) (mst : AuthM5State S) :
    prepareAuthM5RecvNoOPKPure false P k j l msg (eraseTargetCkM5 tk? mst) =
      (prepareAuthM5RecvNoOPKPure false P k j l msg mst).map (fun p =>
        { p with hstDec := eraseTargetCkHyb tk? p.hstDec,
                 tag := p.tag.mapHst (eraseTargetCkHyb tk?) }) := by
  cases tk? with
  | none =>
    simp only [eraseTargetCkHyb, eraseTargetCkM5]
    cases prepareAuthM5RecvNoOPKPure false P k j l msg mst with
    | none => rfl
    | some p => cases p; rename_i tag; cases tag <;> rfl
  | some bk =>
    cases bk with
    | inl k1 =>
      simp only [eraseTargetCkHyb, eraseTargetCkM5]
      unfold prepareAuthM5RecvNoOPKPure; dsimp only
      repeat (first | rfl | split)
    | inr k2 =>
      simp only [eraseTargetCkHyb, eraseTargetCkM5]
      unfold prepareAuthM5RecvNoOPKPure; dsimp only
      repeat (first | rfl | split)

theorem authM5RecvTag_finishPure_erase {S : Setup} (P : Primitives)
    (tk? : Option (BKey S)) (tag : AuthM5RecvTag S) (res : AuthM5RecvScheduleRes S) :
    (tag.mapHst (eraseTargetCkHyb tk?)).finishPure false P (eraseTargetCkRes tk? res) =
      Prod.map id (eraseTargetCkM5 tk?) (tag.finishPure false P res) := by
  rcases res with ⟨opt, rc, rrc, irc, mkc⟩
  cases tag with
  | opk _ _ _ _ _ _ _ msg hstDec | noOpk _ _ _ _ _ _ msg hstDec =>
    cases tk? with
    | none => cases opt <;> rfl
    | some bk =>
      cases bk <;> cases opt with
      | none => rfl
      | some x =>
        rcases x with ⟨_, _, _, _⟩
        simp only [eraseTargetCkHyb, eraseTargetCkRes, AuthM5RecvTag.mapHst, AuthM5RecvTag.finishPure,
          finishAuthM5RecvOPK, finishAuthM5RecvNoOPK, eraseTargetCkM5, Prod.map]
        cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
        | none => simp
        | some sp => rcases sp with ⟨_, sE⟩; cases hC : sE.corrupted <;> simp [hC]

/-- Frozen predicate for `AuthM5SlotTrackState`: once a B2 target key is set (so
    `cSlot < bornKeys.length`) and its root key enters `nonB2RootKeys`, `forgedSlot` can never change. -/
@[expose] def frozenSlotTrack {S : Setup} (cSlot : Nat) (tSt : AuthM5SlotTrackState S) : Prop :=
  cSlot < tSt.bornKeys.length ∧
  match tSt.targetKey? with
  | some (.inr (rk, _)) => tSt.nonB2RootKeys.contains rk = true
  | _ => False

theorem authM5SlotTrackStep_frozen {S : Setup} (P : Primitives) (cSlot : Nat)
    (gq : AuthQuery S) (tSt : AuthM5SlotTrackState S) (hF : frozenSlotTrack cSlot tSt) :
    ∀ x ∈ support (authM5SlotTrackStep S P cSlot gq tSt),
      frozenSlotTrack cSlot x.2 ∧ x.2.forgedSlot = tSt.forgedSlot := by
  rcases hF with ⟨hLen, hMatch⟩
  cases hTk : tSt.targetKey? with
  | none => rw [hTk] at hMatch; exact False.elim hMatch
  | some bk =>
    cases bk with
    | inl _ => rw [hTk] at hMatch; exact False.elim hMatch
    | inr p2 =>
      rcases p2 with ⟨rk, dh⟩; rw [hTk] at hMatch; dsimp only at hMatch
      have hLenNe : (tSt.bornKeys.length == cSlot) = false := beq_false_of_ne (Nat.ne_of_gt hLen)
      have hRec : ∀ p : PreparedAuthM5Recv S,
          ∀ r ∈ support (evalAuthM5SlotTrackRecvSchedule P cSlot tSt p),
            cSlot < r.2.2.1.length ∧ r.2.2.2.1 = some (.inr (rk, dh)) ∧
            r.2.1.contains rk = true ∧ r.2.2.2.2 = false := by
        intro p r hr; unfold evalAuthM5SlotTrackRecvSchedule at hr; dsimp only at hr
        cases hM : p.matchedSess? with
        | some s =>
          rw [hM] at hr; dsimp only at hr; cases hSE : p.sameEph
          · rw [hSE] at hr; simp only [Bool.false_eq_true, ↓reduceIte, hTk, hLenNe] at hr
            cases hBorn : tSt.bornKeys.contains (.inl (s.sid, p.dhRatchet)) <;>
              (rw [hBorn] at hr; simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind,
                support_pure, Set.mem_singleton_iff] at hr; rcases hr with ⟨_, _, rfl⟩)
            · exact ⟨by simp; omega, rfl, hMatch, by simp⟩
            · exact ⟨hLen, rfl, hMatch, by simp⟩
          · rw [hSE] at hr; simp only [↓reduceIte, hTk] at hr
            cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
            | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLen, rfl, hMatch, rfl⟩
            | some sp =>
              rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
              split at hr <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLen, rfl, hMatch, rfl⟩)
        | none =>
          rw [hM] at hr; dsimp only at hr; simp only [MonadAttach.mem_support_bind] at hr
          rcases hr with ⟨dkp, _, rkp, _, hr⟩; cases hU : p.isUncorruptedHonestSender
          · rw [hU] at hr; simp only [Bool.false_eq_true, ↓reduceIte, hTk] at hr
            have hCons : (dkp.1.rootKey :: tSt.nonB2RootKeys).contains rk = true := by
              simp only [List.contains_cons, hMatch, Bool.or_true]
            cases hSp : P.spqrInitRecv dkp.1.pqrKey p.msg.pqRatchetMsg with
            | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLen, rfl, hCons, rfl⟩
            | some sp =>
              rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
              cases hD : P.aeadDec _ _ _ <;>
                (rw [hD] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLen, rfl, hCons, rfl⟩)
          · rw [hU] at hr; simp only [↓reduceIte, hTk, hLenNe] at hr
            cases hC : tSt.nonB2RootKeys.contains dkp.1.rootKey
            · rw [hC] at hr; simp only [Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr
              have hNeRk : dkp.1.rootKey ≠ rk := fun h => by rw [h, hMatch] at hC; cases hC
              have hNeBk : (some (.inr (rk, dh) : BKey S) == some (.inr (dkp.1.rootKey, p.dhRatchet))) = false := by simp [hNeRk.symm]
              cases tSt.bornKeys.contains (.inr (dkp.1.rootKey, p.dhRatchet))
              · exact ⟨by simp; omega, by simp, hMatch, by simp [hNeBk]⟩
              · exact ⟨hLen, by simp, hMatch, by simp [hNeBk]⟩
            · rw [hC] at hr; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr
              exact ⟨hLen, rfl, hMatch, rfl⟩
      have hSame : frozenSlotTrack cSlot tSt := ⟨hLen, by rw [hTk]; exact hMatch⟩
      intro x hx
      cases gq with
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        unfold authM5SlotTrackStep at hx; dsimp only at hx
        split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hSame, rfl⟩
        simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, _, hx⟩
        cases p? with
        | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hSame, rfl⟩
        | some p =>
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨r, hr, rfl⟩
          have hNonB2 : r.2.2.contains rk = true := by
            unfold finishUnifSendPure at hr; dsimp only at hr; simp only [MonadAttach.mem_support_bind] at hr
            rcases hr with ⟨_, _, hr⟩
            cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
            | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
                      cases p.isIdealSend <;> simp only [Bool.false_eq_true, ↓reduceIte, List.contains_cons, hMatch, Bool.or_true]
            | some sp =>
              rcases sp with ⟨_, _, _⟩; rw [hSp] at hr; dsimp only at hr
              cases hId : p.isIdealSend
              · rw [hId] at hr; simp only [Bool.false_eq_true, ↓reduceIte, support_pure,
                    Set.mem_singleton_iff] at hr; subst hr
                simp only [List.contains_cons, hMatch, Bool.or_true]
              · rw [hId] at hr; simp only [↓reduceIte, MonadAttach.mem_support_bind, support_pure,
                    Set.mem_singleton_iff] at hr
                rcases hr with ⟨_, _, _, _, rfl⟩; exact hMatch
          exact ⟨⟨hLen, by dsimp only; rw [hTk]; exact hNonB2⟩, rfl⟩
      | recvOPK k j o msg =>
        unfold authM5SlotTrackStep at hx; dsimp only at hx
        cases hP : prepareAuthM5RecvOPKPure false P k j o msg tSt.mst with
        | none => rw [hP] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hSame, rfl⟩
        | some p =>
          rw [hP] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨r, hr, rfl⟩; obtain ⟨hL', hTk', hC', hF'⟩ := hRec p r hr
          exact ⟨⟨hL', by dsimp only; rw [hTk']; exact hC'⟩, by simp [hF']⟩
      | recvNoOPK k j l msg =>
        unfold authM5SlotTrackStep at hx; dsimp only at hx
        cases hP : prepareAuthM5RecvNoOPKPure false P k j l msg tSt.mst with
        | none => rw [hP] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hSame, rfl⟩
        | some p =>
          rw [hP] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨r, hr, rfl⟩; obtain ⟨hL', hTk', hC', hF'⟩ := hRec p r hr
          exact ⟨⟨hL', by dsimp only; rw [hTk']; exact hC'⟩, by simp [hF']⟩
      | roRootQuery rk0 dh0 =>
        unfold authM5SlotTrackStep at hx; dsimp only at hx
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, _, rfl⟩; exact ⟨⟨hLen, by dsimp only; rw [hTk]; simp only [List.contains_cons, hMatch, Bool.or_true]⟩, rfl⟩
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | revealDhSecrets =>
        unfold authM5SlotTrackStep at hx; dsimp only at hx
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, _, rfl⟩; exact ⟨⟨hLen, by dsimp only; rw [hTk]; exact hMatch⟩, rfl⟩

/-- Coupling invariant between unfrozen `AuthM5SlotTrackState` and unfrozen `AuthM5SlotState`
    under `realCkSeedDist P`. -/
private structure SlotTrackHaltRel {S : Setup} (P : Primitives) (cSlot : Nat)
    (tSt : AuthM5SlotTrackState S) (hSt : AuthM5SlotState S) : Prop where
  mst_eq      : hSt.mst = eraseTargetCkM5 tSt.targetKey? tSt.mst
  nonB2_eq    : hSt.nonB2RootKeys = tSt.nonB2RootKeys
  born_eq     : hSt.bornKeys = tSt.bornKeys
  tk_eq       : hSt.targetKey? = tSt.targetKey?
  forged_eq   : hSt.forgedSlot = tSt.forgedSlot
  not_halted  : hSt.halted = false
  not_frozen  : ¬ frozenSlotTrack cSlot tSt
  b1_inv      : ∀ sid dh,
    (tSt.mst.idealRootCache.find? (fun (k, _) => k == (sid, dh))).isSome =
      tSt.bornKeys.contains (.inl (sid, dh))
  b2_inv      : ∀ rk dh, tSt.nonB2RootKeys.contains rk = false →
    (tSt.mst.hyb.base.rootRoCache.find? (fun (k, _) => k == (rk, dh))).isSome =
      tSt.bornKeys.contains (.inr (rk, dh))
  tk_none_le  : tSt.targetKey? = none → tSt.bornKeys.length ≤ cSlot
  tk_some_lt  : ∀ bk, tSt.targetKey? = some bk →
    tSt.bornKeys.contains bk = true ∧ cSlot < tSt.bornKeys.length
  tk_b1_seed  : ∀ sid dh, tSt.targetKey? = some (.inl (sid, dh)) →
    ∃ r ck, tSt.mst.idealRootCache.find? (fun (k, _) => k == (sid, dh)) = some ((sid, dh), (r, ck)) ∧
      hSt.targetMkSeed? = some (P.chainKdfSeed ck)
  tk_b2_seed  : ∀ rk dh, tSt.targetKey? = some (.inr (rk, dh)) →
    ∃ r ck, tSt.mst.hyb.base.rootRoCache.find? (fun (k, _) => k == (rk, dh)) = some ((rk, dh), (r, ck)) ∧
      hSt.targetMkSeed? = some (P.chainKdfSeed ck)

private theorem pqxdhAuthImpl1KeyG_other_map_rrc {S : Setup} (P : Primitives)
    (f : List ((Bytes × Bytes) × (Bytes × Bytes)) → List ((Bytes × Bytes) × (Bytes × Bytes)))
    (q : AuthQuery S) (st : AuthState S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) ∧
      ∀ rk dh, q ≠ .roRootQuery rk dh) :
    (pqxdhAuthImpl1KeyG true false S P q).run { st with rootRoCache := f st.rootRoCache } =
      Prod.map id (fun s => { s with rootRoCache := f s.rootRoCache }) <$>
        (pqxdhAuthImpl1KeyG true false S P q).run st := by
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2.1 trivial)
  | roRootQuery rk dh => exact False.elim (hOther.2.2 rk dh rfl)
  | initPrin u | genOPK u _ _ =>
    unfold pqxdhAuthImpl1KeyG; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split; · simp [StateT.run_pure]
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      pure_bind, map_bind, bind_assoc]; exact bind_congr fun _ => by simp
  | corruptIK u =>
    unfold pqxdhAuthImpl1KeyG; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.principals.find? (fun (idx, _) => idx == u.val) <;> simp [StateT.run_pure, StateT.run_set]
  | genSPK u j =>
    unfold pqxdhAuthImpl1KeyG; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split; · simp [StateT.run_pure]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp [StateT.run_pure]
    | some _ =>
      dsimp only; simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, pure_bind, map_bind, bind_assoc]
      exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => by simp
  | registerKey pk =>
    unfold pqxdhAuthImpl1KeyG; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases registerAdvKey P st.advKeys pk <;> simp [StateT.run_pure, StateT.run_set]
  | roQuery inp =>
    unfold pqxdhAuthImpl1KeyG; dsimp only
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, map_bind, bind_assoc]
    exact bind_congr fun _ => by simp
  | revealDhSecrets => unfold pqxdhAuthImpl1KeyG; dsimp only; simp [StateT.run_pure]

private theorem pqxdhAuthImpl1KeyG_other_preserves_rrc {S : Setup} (P : Primitives)
    (q : AuthQuery S) (st : AuthState S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) ∧
      ∀ rk dh, q ≠ .roRootQuery rk dh) :
    ∀ x ∈ support ((pqxdhAuthImpl1KeyG true false S P q).run st),
      x.2.rootRoCache = st.rootRoCache := by
  intro x hx
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2.1 trivial)
  | roRootQuery rk dh => exact False.elim (hOther.2.2 rk dh rfl)
  | initPrin u | genOPK u _ _ =>
    unfold pqxdhAuthImpl1KeyG at hx; dsimp only at hx; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    split at hx; · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl
  | corruptIK u =>
    unfold pqxdhAuthImpl1KeyG at hx; dsimp only at hx; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    cases hP : st.principals.find? (fun (idx, _) => idx == u.val) <;>
      (rw [hP] at hx; simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl)
  | genSPK u j =>
    unfold pqxdhAuthImpl1KeyG at hx; dsimp only at hx; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    split at hx; · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    cases hP : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => rw [hP] at hx; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    | some _ =>
      rw [hP] at hx; dsimp only at hx
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, _, _, _, _, _, _, rfl⟩; rfl
  | registerKey pk =>
    unfold pqxdhAuthImpl1KeyG at hx; dsimp only at hx; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    cases hR : registerAdvKey P st.advKeys pk <;>
      (rw [hR] at hx; simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl)
  | roQuery inp =>
    unfold pqxdhAuthImpl1KeyG at hx; dsimp only at hx
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl
  | revealDhSecrets =>
    unfold pqxdhAuthImpl1KeyG at hx; dsimp only at hx
    simp only [StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; rfl

theorem slotBase_isTargetB2RootKey_eq_true_iff {S : Setup} (tk? : Option (BKey S)) (rk : Bytes) :
    isTargetB2RootKey tk? rk = true ↔ ∃ dh, tk? = some (.inr (rk, dh)) := by
  cases tk? with
  | none => simp [isTargetB2RootKey]
  | some bk =>
    cases bk with
    | inl _ => simp [isTargetB2RootKey]
    | inr p =>
      rcases p with ⟨rk', dh⟩
      simp only [isTargetB2RootKey, beq_iff_eq]
      exact ⟨fun h => ⟨dh, by rw [h]⟩, fun ⟨_, h⟩ => by injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).1⟩

theorem slotBase_finishAuthM5SendNoP_erase {S : Setup} (tk? : Option (BKey S))
    (sid : SessionId S) (uEntry : PrincipalEntry) (peerP? : Option (ℕ × PrincipalEntry))
    (isFresh isIdeal : Bool) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool) (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes) (mk : MessageKeys)
    (ad aeadCt msgPlain : Bytes) (rc : List (Bytes × DRKey))
    (rrc : List ((Bytes × Bytes) × (Bytes × Bytes))) (mst : AuthM5State S) :
    finishAuthM5SendNoP sid uEntry peerP? isFresh isIdeal bundle m0 m1
      ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain rc
      (eraseTargetCkM5 tk?
        { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := rrc } } }).hyb.base.rootRoCache
      (eraseTargetCkM5 tk? mst) =
    Prod.map id (eraseTargetCkM5 tk?)
      (finishAuthM5SendNoP sid uEntry peerP? isFresh isIdeal bundle m0 m1
        ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
        spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain rc rrc mst) := by
  unfold finishAuthM5SendNoP
  cases peerP? <;> (cases tk? with | none => simp [eraseTargetCkM5] | some bk => cases bk <;> rfl)

theorem slotBase_finishAuthM5SendNoP_caches {S : Setup}
    (sid : SessionId S) (uEntry : PrincipalEntry) (peerP? : Option (ℕ × PrincipalEntry))
    (isFresh isIdeal : Bool) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool) (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes) (mk : MessageKeys)
    (ad aeadCt msgPlain : Bytes) (rc : List (Bytes × DRKey))
    (rrc : List ((Bytes × Bytes) × (Bytes × Bytes))) (mst : AuthM5State S) :
    (finishAuthM5SendNoP sid uEntry peerP? isFresh isIdeal bundle m0 m1
      ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain rc rrc mst).2.idealRootCache = mst.idealRootCache ∧
    (finishAuthM5SendNoP sid uEntry peerP? isFresh isIdeal bundle m0 m1
      ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain rc rrc mst).2.hyb.base.rootRoCache = rrc := by
  unfold finishAuthM5SendNoP; cases peerP? <;> exact ⟨rfl, rfl⟩

theorem slotBase_authM5RecvTag_finishPure_caches {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (res : AuthM5RecvScheduleRes S) :
    (tag.finishPure false P res).2.idealRootCache = res.2.2.2.1 ∧
    (tag.finishPure false P res).2.hyb.base.rootRoCache = res.2.2.1 := by
  rcases res with ⟨opt, rc, rrc, irc, mkc⟩
  cases tag with
  | opk _ _ _ _ _ _ _ msg hstDec | noOpk _ _ _ _ _ _ msg hstDec =>
    cases opt with
    | none => exact ⟨rfl, rfl⟩
    | some x =>
      rcases x with ⟨_, _, _, _⟩
      simp only [AuthM5RecvTag.finishPure, finishAuthM5RecvOPK, finishAuthM5RecvNoOPK]
      cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none => simp
      | some sp => rcases sp with ⟨_, sE⟩; cases hC : sE.corrupted <;> simp [hC]

theorem slotBase_prepareAuthM5RecvOPKPure_hstDec_base {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S)
    (hP : prepareAuthM5RecvOPKPure false P k j o msg mst = some p) :
    p.hstDec.base = mst.hyb.base := by
  unfold prepareAuthM5RecvOPKPure at hP; dsimp only at hP
  repeat (split at hP; · cases hP)
  cases h1 : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rw [h1] at hP; cases hP
  | some kp =>
    cases h2 : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rw [h1, h2] at hP; cases hP
    | some bp =>
      cases h3 : mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => rw [h1, h2, h3] at hP; cases hP
      | some op =>
        rw [h1, h2, h3] at hP; dsimp only at hP
        split at hP; · cases hP
        split at hP; · cases hP
        cases hK : P.kemDecaps bp.2.pqspkSk msg.hdr.kemCt with
        | none => rw [hK] at hP; cases hP
        | some ss => rw [hK] at hP; injection hP with h'; subst h'; rfl

theorem slotBase_prepareAuthM5RecvNoOPKPure_hstDec_base {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S)
    (hP : prepareAuthM5RecvNoOPKPure false P k j l msg mst = some p) :
    p.hstDec.base = mst.hyb.base := by
  unfold prepareAuthM5RecvNoOPKPure at hP; dsimp only at hP
  repeat (split at hP; · cases hP)
  cases h1 : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rw [h1] at hP; cases hP
  | some kp =>
    cases h2 : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rw [h1, h2] at hP; cases hP
    | some bp =>
      rw [h1, h2] at hP; dsimp only at hP
      split at hP; · cases hP
      cases hK : P.kemDecaps bp.2.pqspkSk msg.hdr.kemCt with
      | none => rw [hK] at hP; cases hP
      | some ss => rw [hK] at hP; injection hP with h'; subst h'; rfl

theorem authM5Step_other_preserves_caches {S : Setup} (P : Primitives)
    (q : AuthQuery S) (mst : AuthM5State S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) ∧
      ∀ rk dh, q ≠ .roRootQuery rk dh) :
    ∀ x ∈ support (authM5Step .g4_fn false S P q mst),
      x.2.idealRootCache = mst.idealRootCache ∧
      x.2.hyb.base.rootRoCache = mst.hyb.base.rootRoCache := by
  intro x hx
  have hRun : authM5Step .g4_fn false S P q mst =
      ((pqxdhAuthImpl1KeyG true false S P q).run mst.hyb.base >>= fun (resp, st') =>
        pure (resp, { mst with hyb := { mst.hyb with base := st' } })) := by
    unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2.1 trivial)
    | roRootQuery rk dh => exact False.elim (hOther.2.2 rk dh rfl)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets => rfl
  rw [hRun, MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨y, hy, hx⟩
  simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
  exact ⟨rfl, pqxdhAuthImpl1KeyG_other_preserves_rrc P q mst.hyb.base hOther y hy⟩

theorem authM5Step_other_erase {S : Setup} (P : Primitives)
    (tk? : Option (BKey S)) (q : AuthQuery S) (mst : AuthM5State S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) ∧
      ∀ rk dh, q ≠ .roRootQuery rk dh) :
    authM5Step .g4_fn false S P q (eraseTargetCkM5 tk? mst) =
      Prod.map id (eraseTargetCkM5 tk?) <$> authM5Step .g4_fn false S P q mst := by
  have hRun : ∀ m : AuthM5State S, authM5Step .g4_fn false S P q m =
      ((pqxdhAuthImpl1KeyG true false S P q).run m.hyb.base >>= fun (resp, st') =>
        pure (resp, { m with hyb := { m.hyb with base := st' } })) := by
    intro m; unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2.1 trivial)
    | roRootQuery rk dh => exact False.elim (hOther.2.2 rk dh rfl)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets => rfl
  rw [hRun, hRun]
  cases tk? with
  | none =>
    have hId : Prod.map (id : AuthResponse → AuthResponse) (eraseTargetCkM5 (S := S) none) = id := by
      funext ⟨_, _⟩; rfl
    rw [hId, id_map]; rfl
  | some bk =>
    cases bk with
    | inl k1 =>
      simp only [eraseTargetCkM5, map_bind]
      refine bind_congr fun y => by simp [eraseTargetCkM5]
    | inr k2 =>
      dsimp only [eraseTargetCkM5]
      rw [pqxdhAuthImpl1KeyG_other_map_rrc P (eraseTargetCkCache k2) q mst.hyb.base hOther,
        bind_map_left, map_bind]
      refine bind_congr fun y => by simp [eraseTargetCkM5]

/-- Exact equivalence between unhalted `runAuthM5SlotTrack` and halt-on-kill `runAuthM5SlotHalt`
    under `realCkSeedDist P`. -/
theorem evalDist_slotTrack_eq_slotHalt_real (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (cSlot : Nat) :
    𝒟[runAuthM5SlotTrack S P A cSlot] =
      𝒟[runAuthM5SlotHalt (.sampleMkSeed (realCkSeedDist P)) S P A cSlot] := by
  unfold runAuthM5SlotTrack runAuthM5SlotHalt
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
  refine evalDist_frozen_bisim_m5
    (R := SlotTrackHaltRel P cSlot)
    (frozen1 := frozenSlotTrack cSlot)
    (frozen2 := fun hSt => hSt.halted = true)
    (obs1 := fun tSt => tSt.forgedSlot)
    (obs2 := fun hSt => hSt.forgedSlot)
    (impl1 := fun q => StateT.mk (authM5SlotTrackStep S P cSlot q))
    (impl2 := fun q => StateT.mk (authM5SlotHaltStep (.sampleMkSeed (realCkSeedDist P)) S P cSlot q))
    (fun gq tSt hF x hx => authM5SlotTrackStep_frozen P cSlot gq tSt hF x hx)
    (fun gq hSt hF x hx => by
      simp only [StateT.run_mk, authM5SlotHaltStep, hF, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact ⟨hF, rfl⟩)
    (fun _ _ hR => hR.forged_eq.symm)
    ?_ A.run (AuthM5SlotTrackState.empty S secb) (AuthM5SlotState.empty S secb)
    { mst_eq := rfl, nonB2_eq := rfl, born_eq := rfl, tk_eq := rfl, forged_eq := rfl,
      not_halted := rfl, not_frozen := by intro ⟨h, _⟩; simp [AuthM5SlotTrackState.empty] at h,
      b1_inv := by simp [AuthM5SlotTrackState.empty, AuthM5State.empty],
      b2_inv := by simp [AuthM5SlotTrackState.empty, AuthM5State.empty, AuthHybridState.empty, AuthState.empty],
      tk_none_le := by simp [AuthM5SlotTrackState.empty],
      tk_some_lt := by simp [AuthM5SlotTrackState.empty],
      tk_b1_seed := by simp [AuthM5SlotTrackState.empty],
      tk_b2_seed := by simp [AuthM5SlotTrackState.empty] }
  intro gq tSt hSt hR f1 f2 hContR hContF
  simp only [StateT.run_mk]
  have hNonKillRrc : ∀ (rk0 dh0 : Bytes) (hNotRk : isTargetB2RootKey tSt.targetKey? rk0 = false)
      (rkp : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes))
      (_hrkp : rkp ∈ support (evalRootKdfOrRo true P tSt.mst.hyb.base.rootRoCache rk0 dh0)),
      (¬ frozenSlotTrack cSlot { tSt with nonB2RootKeys := rk0 :: tSt.nonB2RootKeys }) ∧
      (∀ r0 d0, (rk0 :: tSt.nonB2RootKeys).contains r0 = false →
        (rkp.2.find? (fun (k, _) => k == (r0, d0))).isSome = tSt.bornKeys.contains (.inr (r0, d0))) ∧
      (∀ r0 d0, tSt.targetKey? = some (.inr (r0, d0)) →
        ∃ r ck, rkp.2.find? (fun (k, _) => k == (r0, d0)) = some ((r0, d0), (r, ck)) ∧
          hSt.targetMkSeed? = some (P.chainKdfSeed ck)) := by
    intro rk0 dh0 hNotRk rkp hrkp
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨hL, hM⟩
      cases hTk : tSt.targetKey? with
      | none => rw [hTk] at hM; exact hM
      | some bk =>
        cases bk with
        | inl _ => rw [hTk] at hM; exact hM
        | inr p2 =>
          rw [hTk] at hM hNotRk; simp only [isTargetB2RootKey, beq_eq_false_iff_ne] at hNotRk
          simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hM
          exact hM.elim hNotRk (fun hOld => hR.not_frozen ⟨hL, by rw [hTk]; exact hOld⟩)
    · intro r0 d0 hC
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hC
      rw [evalRootKdfOrRo_true_find?_ne P tSt.mst.hyb.base.rootRoCache rk0 dh0 r0 d0
        (fun h => hC.1 (congrArg Prod.fst h).symm) rkp hrkp]
      exact hR.b2_inv r0 d0 hC.2
    · intro r0 d0 hTk
      rw [hTk] at hNotRk; simp only [isTargetB2RootKey, beq_eq_false_iff_ne] at hNotRk
      rw [evalRootKdfOrRo_true_find?_ne P tSt.mst.hyb.base.rootRoCache rk0 dh0 r0 d0
        (fun h => hNotRk (congrArg Prod.fst h).symm) rkp hrkp]
      exact hR.tk_b2_seed r0 d0 hTk
  have hSendHelper : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
      𝒟[(prepareAuthM5SendPure false false P sid u bundle m0 m1 tSt.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, tSt)
          | some p =>
            finishUnifSendPure P p tSt.mst tSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
            pure (resp, { tSt with mst := mst', nonB2RootKeys := nonB2' })) >>= f1] =
      𝒟[(prepareAuthM5SendPure false false P sid u bundle m0 m1 hSt.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, hSt)
          | some p =>
            if !p.isIdealSend && isTargetB2RootKey hSt.targetKey? p.drKey.rootKey then
              pure (.noneResp, { hSt with halted := true })
            else
              finishUnifSendPure P p hSt.mst hSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
              pure (resp, { hSt with mst := mst', nonB2RootKeys := nonB2', halted := false })) >>= f2] := by
    intro sid u bundle m0 m1
    set hKillSt : AuthM5SlotState S := { hSt with halted := true }
    rw [hR.mst_eq, hR.nonB2_eq, hR.tk_eq]
    have hF := eraseTargetCkM5_base_fields tSt.targetKey? tSt.mst
    have hSecb : (eraseTargetCkM5 tSt.targetKey? tSt.mst).hyb.base.secb = tSt.mst.hyb.base.secb := by
      cases hTk : tSt.targetKey? with | none => rfl | some bk => cases bk <;> rfl
    unfold prepareAuthM5SendPure; dsimp only
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1,
      hF.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.1, hSecb]
    split; · simp only [pure_bind]; exact hContR _ _ _ hR
    split; · simp only [pure_bind]; exact hContR _ _ _ hR
    cases tSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp only [pure_bind]; exact hContR _ _ _ hR
    | some up =>
      rcases up with ⟨_, uEntry⟩; dsimp only
      have hNonIdeal : ∀ (peerP? : Option (ℕ × PrincipalEntry)) (isFreshPeer : Bool)
          (ekASk ephASk spqrCoins ss kemCt msgPlain : Bytes),
          let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
          let dh2 := P.x25519 ekASk bundle.ikB
          let dh3 := P.x25519 ekASk bundle.spkB
          let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
          let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
          let mkP (dk : DRKey) (rc : List (Bytes × DRKey))
              (rkp : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes)) : PreparedAuthM5Send S := {
            sid := sid, uEntry := uEntry, peerPrincipal? := peerP?, isFreshPeer := isFreshPeer,
            isIdealSend := false, bundle := bundle, m0 := m0, m1 := m1,
            ekASk := ekASk, ekAPk := P.x25519Base ekASk, ss := ss, kemCt := kemCt,
            ephASk := ephASk, ephAPk := P.x25519Base ephASk, spqrCoins := spqrCoins,
            spkHon := (checkBundleProvenanceExact P tSt.mst.hyb.base.principals tSt.mst.hyb.base.spkBundles tSt.mst.hyb.base.opkEntries bundle).1,
            opkHon := (checkBundleProvenanceExact P tSt.mst.hyb.base.principals tSt.mst.hyb.base.spkBundles tSt.mst.hyb.base.opkEntries bundle).2.1,
            pqspkHon := (checkBundleProvenanceExact P tSt.mst.hyb.base.principals tSt.mst.hyb.base.spkBundles tSt.mst.hyb.base.opkEntries bundle).2.2,
            drKey := dk, rk1 := rkp.1.1, ck1_0 := rkp.1.2, msgPlain := msgPlain,
            roCache' := rc, rootRoCache' := rkp.2 }
          𝒟[evalHkdfOrRo true P tSt.mst.hyb.base.roCache secrets >>= fun dkp =>
              evalRootKdfOrRo true P tSt.mst.hyb.base.rootRoCache dkp.1.rootKey (P.x25519 ephASk bundle.spkB) >>= fun rkp =>
              finishUnifSendPure P (mkP dkp.1 dkp.2 rkp) tSt.mst tSt.nonB2RootKeys >>= fun r =>
              f1 (r.1, { tSt with mst := r.2.1, nonB2RootKeys := r.2.2 })] =
          𝒟[evalHkdfOrRo true P tSt.mst.hyb.base.roCache secrets >>= fun dkp =>
              evalRootKdfOrRo true P (eraseTargetCkM5 tSt.targetKey? tSt.mst).hyb.base.rootRoCache dkp.1.rootKey (P.x25519 ephASk bundle.spkB) >>= fun rkp =>
              (if isTargetB2RootKey tSt.targetKey? dkp.1.rootKey = true then
                pure (.noneResp, hKillSt)
              else
                finishUnifSendPure P (mkP dkp.1 dkp.2 rkp) (eraseTargetCkM5 tSt.targetKey? tSt.mst) tSt.nonB2RootKeys >>= fun r =>
                pure (r.1, { hSt with mst := r.2.1, nonB2RootKeys := r.2.2, targetKey? := tSt.targetKey?, halted := false })) >>= f2] := by
        intro peerP? isFreshPeer ekASk ephASk spqrCoins ss kemCt msgPlain dh1 dh2 dh3 dh4? secrets mkP
        refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dkp _ => ?_
        rcases dkp with ⟨drKey, roCache'⟩; dsimp only
        by_cases hIsRk : isTargetB2RootKey tSt.targetKey? drKey.rootKey = true
        · simp only [hIsRk, ↓reduceIte, pure_bind]
          rcases (slotBase_isTargetB2RootKey_eq_true_iff _ _).mp hIsRk with ⟨dh0, hTk0⟩
          have hLt0 : cSlot < tSt.bornKeys.length := (hR.tk_some_lt _ hTk0).2
          have hLeft : ∀ rkp : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes),
              𝒟[finishUnifSendPure P (mkP drKey roCache' rkp) tSt.mst tSt.nonB2RootKeys >>= fun r =>
                f1 (r.1, { tSt with mst := r.2.1, nonB2RootKeys := r.2.2 })] = 𝒟[f2 (.noneResp, hKillSt)] := by
            intro rkp
            have hSupp : ∀ r ∈ support (finishUnifSendPure P (mkP drKey roCache' rkp) tSt.mst tSt.nonB2RootKeys),
                𝒟[f1 (r.1, { tSt with mst := r.2.1, nonB2RootKeys := r.2.2 })] = 𝒟[f2 (.noneResp, hKillSt)] := by
              intro r hr
              have hMem : r.2.2.contains drKey.rootKey = true := by
                unfold finishUnifSendPure at hr
                dsimp only [mkP] at hr
                simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hr
                cases hSp : P.spqrInitSend drKey.pqrKey spqrCoins with
                | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; simp
                | some sp => rcases sp with ⟨_, _, _⟩; rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; simp
              exact hContF r.1 .noneResp { tSt with mst := r.2.1, nonB2RootKeys := r.2.2 }
                hKillSt ⟨hLt0, by dsimp only; rw [hTk0]; exact hMem⟩ rfl hR.forged_eq.symm
            rw [OracleComp.evalDist_bind_congr_of_support _ _ _ hSupp, OracleComp.evalDist_bind_const]
          rw [OracleComp.evalDist_bind_congr_of_support _ _ _ (fun rkp _ => hLeft rkp),
            OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const]
        · have hNotRk : isTargetB2RootKey tSt.targetKey? drKey.rootKey = false := Bool.eq_false_iff.mpr hIsRk
          have hNeTk : tSt.targetKey? ≠ some (.inr (drKey.rootKey, P.x25519 ephASk bundle.spkB)) :=
            fun hEq => by rw [hEq] at hNotRk; simp [isTargetB2RootKey] at hNotRk
          simp only [hNotRk, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          rw [evalRootKdfOrRo_erase_ne P tSt.targetKey? drKey.rootKey (P.x25519 ephASk bundle.spkB) hNeTk tSt.mst,
              bind_map_left]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp hrkp => ?_
          obtain ⟨hNotFrz', hRrcInv, hTkB2'⟩ := hNonKillRrc drKey.rootKey (P.x25519 ephASk bundle.spkB) hNotRk rkp hrkp
          rcases rkp with ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only [Prod.map, id] at hRrcInv hTkB2' ⊢
          simp only [finishUnifSendPure, mkP, Bool.false_eq_true, ↓reduceIte, pure_bind]
          cases P.spqrInitSend drKey.pqrKey spqrCoins with
          | none =>
            simp only [pure_bind]
            exact hContR .noneResp _ _ { hR with
              mst_eq := by cases hTk : tSt.targetKey? with | none => rfl | some bk => cases bk <;> rfl
              nonB2_eq := rfl, tk_eq := rfl, not_halted := rfl, not_frozen := hNotFrz',
              b2_inv := hRrcInv, tk_b2_seed := hTkB2' }
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only; simp only [pure_bind]
            rw [slotBase_finishAuthM5SendNoP_erase]; dsimp only [Prod.map, id]
            exact hContR _ _ _ { hR with
              mst_eq := rfl, nonB2_eq := rfl, tk_eq := rfl, not_halted := rfl, not_frozen := hNotFrz',
              b1_inv := fun s0 d0 => by rw [(slotBase_finishAuthM5SendNoP_caches ..).1]; exact hR.b1_inv s0 d0,
              b2_inv := fun r0 d0 hc => by rw [(slotBase_finishAuthM5SendNoP_caches ..).2]; exact hRrcInv r0 d0 hc,
              tk_b1_seed := fun s0 d0 htk => by rw [(slotBase_finishAuthM5SendNoP_caches ..).1]; exact hR.tk_b1_seed s0 d0 htk,
              tk_b2_seed := fun r0 d0 htk => by rw [(slotBase_finishAuthM5SendNoP_caches ..).2]; exact hTkB2' r0 d0 htk }
      have hIdeal : ∀ (peerP? : Option (ℕ × PrincipalEntry)) (isFreshPeer : Bool)
          (ekASk ephASk spqrCoins ss kemCt msgPlain : Bytes),
          let mkP (dk : DRKey) (rk1 ck1_0 : Bytes) (rrc : List
              ((Bytes × Bytes) × Bytes × Bytes)) : PreparedAuthM5Send S := {
            sid := sid, uEntry := uEntry, peerPrincipal? := peerP?, isFreshPeer := isFreshPeer,
            isIdealSend := true, bundle := bundle, m0 := m0, m1 := m1,
            ekASk := ekASk, ekAPk := P.x25519Base ekASk, ss := ss, kemCt := kemCt,
            ephASk := ephASk, ephAPk := P.x25519Base ephASk, spqrCoins := spqrCoins,
            spkHon := (checkBundleProvenanceExact P tSt.mst.hyb.base.principals tSt.mst.hyb.base.spkBundles tSt.mst.hyb.base.opkEntries bundle).1,
            opkHon := (checkBundleProvenanceExact P tSt.mst.hyb.base.principals tSt.mst.hyb.base.spkBundles tSt.mst.hyb.base.opkEntries bundle).2.1,
            pqspkHon := (checkBundleProvenanceExact P tSt.mst.hyb.base.principals tSt.mst.hyb.base.spkBundles tSt.mst.hyb.base.opkEntries bundle).2.2,
            drKey := dk, rk1 := rk1, ck1_0 := ck1_0, msgPlain := msgPlain,
            roCache' := tSt.mst.hyb.base.roCache, rootRoCache' := rrc }
          𝒟[sampleDRKey96 >>= fun drKey => sampleBytes32 >>= fun rk1 => sampleBytes32 >>= fun ck1_0 =>
              finishUnifSendPure P (mkP drKey rk1 ck1_0 tSt.mst.hyb.base.rootRoCache) tSt.mst tSt.nonB2RootKeys >>= fun r =>
              f1 (r.1, { tSt with mst := r.2.1, nonB2RootKeys := r.2.2 })] =
          𝒟[sampleDRKey96 >>= fun drKey => sampleBytes32 >>= fun rk1 => sampleBytes32 >>= fun ck1_0 =>
              finishUnifSendPure P (mkP drKey rk1 ck1_0 (eraseTargetCkM5 tSt.targetKey? tSt.mst).hyb.base.rootRoCache)
                (eraseTargetCkM5 tSt.targetKey? tSt.mst) tSt.nonB2RootKeys >>= fun r =>
              f2 (r.1, { hSt with mst := r.2.1, nonB2RootKeys := r.2.2, targetKey? := tSt.targetKey?, halted := false })] := by
        intro peerP? isFreshPeer ekASk ephASk spqrCoins ss kemCt msgPlain mkP
        refine OracleComp.evalDist_bind_congr_of_support sampleDRKey96 _ _ fun drKey _ =>
          OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rk1 _ =>
          OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ck1_0 _ => ?_
        simp only [finishUnifSendPure, mkP, ↓reduceIte, bind_assoc, pure_bind]
        refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ms _ =>
          OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun cn _ => ?_
        cases P.spqrInitSend drKey.pqrKey spqrCoins with
        | none =>
          exact hContR .noneResp _ _ { hR with
            mst_eq := by cases hTk : tSt.targetKey? with | none => rfl | some bk => cases bk <;> rfl
            nonB2_eq := rfl, tk_eq := rfl, not_halted := rfl }
        | some sp =>
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only; simp only [bind_assoc]
          refine OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80 _ _ fun mk _ =>
            OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun t _ => ?_
          simp only [pure_bind]
          have hEraseIdRrc : (eraseTargetCkM5 tSt.targetKey? tSt.mst).hyb.base.rootRoCache =
              (eraseTargetCkM5 tSt.targetKey? { tSt.mst with hyb := { tSt.mst.hyb with
                base := { tSt.mst.hyb.base with rootRoCache := tSt.mst.hyb.base.rootRoCache } } }).hyb.base.rootRoCache := rfl
          rw [hEraseIdRrc, slotBase_finishAuthM5SendNoP_erase]; dsimp only [Prod.map, id]
          exact hContR _ _ _ { hR with
            mst_eq := rfl, nonB2_eq := rfl, tk_eq := rfl, not_halted := rfl,
            b1_inv := fun s0 d0 => by rw [(slotBase_finishAuthM5SendNoP_caches ..).1]; exact hR.b1_inv s0 d0,
            b2_inv := fun r0 d0 hc => by rw [(slotBase_finishAuthM5SendNoP_caches ..).2]; exact hR.b2_inv r0 d0 hc,
            tk_b1_seed := fun s0 d0 htk => by rw [(slotBase_finishAuthM5SendNoP_caches ..).1]; exact hR.tk_b1_seed s0 d0 htk,
            tk_b2_seed := fun r0 d0 htk => by rw [(slotBase_finishAuthM5SendNoP_caches ..).2]; exact hR.tk_b2_seed r0 d0 htk }
      generalize findHonestPrincipal P tSt.mst.hyb.base.principals bundle.ikB = peerP?
      rcases peerP? with _ | ⟨pIdx, pE⟩
      · dsimp only
        split; · simp only [pure_bind]; exact hContR _ _ _ hR
        split; · simp only [pure_bind]; exact hContR _ _ _ hR
        simp only [bind_assoc]
        refine OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun ekASk _ =>
          OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun kemCoins _ =>
          OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun ephASk _ =>
          OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun spqrCoins _ => ?_
        split; · simp only [pure_bind]; exact hContR _ _ _ hR
        cases P.kemEncaps bundle.pqspkB kemCoins with
        | none => simp only [pure_bind]; exact hContR _ _ _ hR
        | some km =>
          rcases km with ⟨ss, kemCt⟩; dsimp only; unfold sampleSendDrKeyPure sampleSendRkPure
          simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              Bool.not_false, Bool.true_and, bind_assoc, pure_bind]
          exact hNonIdeal none false ekASk ephASk spqrCoins ss kemCt m0
      · dsimp only
        split; · simp only [pure_bind]; exact hContR _ _ _ hR
        split; · simp only [pure_bind]; exact hContR _ _ _ hR
        simp only [bind_assoc]
        refine OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun ekASk _ =>
          OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun kemCoins _ =>
          OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun ephASk _ =>
          OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun spqrCoins _ => ?_
        split; · simp only [pure_bind]; exact hContR _ _ _ hR
        cases P.kemEncaps bundle.pqspkB kemCoins with
        | none => simp only [pure_bind]; exact hContR _ _ _ hR
        | some km =>
          rcases km with ⟨ss, kemCt⟩; dsimp only; unfold sampleSendDrKeyPure sampleSendRkPure
          simp only [Option.isSome_some, Bool.true_and]
          generalize (!pE.corrupted ||
              (checkBundleSpkHonIdeal P tSt.mst.hyb.base.principals tSt.mst.hyb.base.spkBundles bundle &&
            (checkBundleProvenanceExact P tSt.mst.hyb.base.principals tSt.mst.hyb.base.spkBundles tSt.mst.hyb.base.opkEntries bundle).2.2)) = isId
          cases isId
          · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
            exact hNonIdeal (some (pIdx, pE)) (!pE.corrupted) ekASk ephASk spqrCoins ss kemCt
              (if !pE.corrupted then (if tSt.mst.hyb.base.secb then m1 else m0) else m0)
          · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
            exact hIdeal (some (pIdx, pE)) (!pE.corrupted) ekASk ephASk spqrCoins ss kemCt
              (if !pE.corrupted then (if tSt.mst.hyb.base.secb then m1 else m0) else m0)
  have hRecvHelper : ∀ (p : PreparedAuthM5Recv S), p.hstDec.base = tSt.mst.hyb.base →
      (let pE : PreparedAuthM5Recv S :=
        { p with hstDec := eraseTargetCkHyb tSt.targetKey? p.hstDec,
                 tag := p.tag.mapHst (eraseTargetCkHyb tSt.targetKey?) }
       𝒟[(evalAuthM5SlotTrackRecvSchedule P cSlot tSt p >>= fun r =>
            let (resp, mst') := p.tag.finishPure false P r.1
            pure (resp, ({
              mst := mst', nonB2RootKeys := r.2.1, bornKeys := r.2.2.1,
              targetKey? := r.2.2.2.1, forgedSlot := tSt.forgedSlot || r.2.2.2.2 } : AuthM5SlotTrackState S))) >>= f1] =
       𝒟[(evalAuthM5SlotHaltRecvSchedule P (.sampleMkSeed (realCkSeedDist P)) cSlot hSt pE >>= fun res? =>
            match res? with
            | none => pure (.noneResp, { hSt with halted := true })
            | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
              let (resp, mst') := pE.tag.finishPure false P schedRes
              pure (resp, ({
                mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
                targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
                halted := false, forgedSlot := hSt.forgedSlot || fS } : AuthM5SlotState S))) >>= f2]) := by
    intro p hBaseEq; dsimp only
    set hKillSt : AuthM5SlotState S := { hSt with halted := true }
    have hBaseE : (eraseTargetCkHyb tSt.targetKey? p.hstDec).base.roCache = tSt.mst.hyb.base.roCache ∧
        (eraseTargetCkHyb tSt.targetKey? p.hstDec).base.rootRoCache =
          (eraseTargetCkM5 tSt.targetKey? tSt.mst).hyb.base.rootRoCache := by
      unfold eraseTargetCkHyb eraseTargetCkM5
      cases tSt.targetKey? with
      | none => exact ⟨by rw [hBaseEq], by rw [hBaseEq]⟩
      | some bk => cases bk <;> exact ⟨by rw [hBaseEq], by rw [hBaseEq]⟩
    have hMkcE : (eraseTargetCkM5 tSt.targetKey? tSt.mst).mkSaltCache = tSt.mst.mkSaltCache :=
      (eraseTargetCkM5_base_fields tSt.targetKey? tSt.mst).2.2.2.2.2.2.2.2.2.2
    have hFinishNonTarget : ∀ opt rc' rrc' irc' nonB2' born' fS
        (hNotFrz : ¬ frozenSlotTrack cSlot
          { mst := (p.tag.finishPure false P (opt, rc', rrc', irc', tSt.mst.mkSaltCache)).2,
            nonB2RootKeys := nonB2', bornKeys := born', targetKey? := tSt.targetKey?,
            forgedSlot := tSt.forgedSlot || fS })
        (hB1 : ∀ s0 d0, (irc'.find? (fun (k, _) => k == (s0, d0))).isSome = born'.contains (.inl (s0, d0)))
        (hB2 : ∀ r0 d0, nonB2'.contains r0 = false → (rrc'.find? (fun (k, _) => k == (r0,
            d0))).isSome = born'.contains (.inr (r0, d0)))
        (hNoneLe : tSt.targetKey? = none → born'.length ≤ cSlot)
        (hSomeLt : ∀ bk, tSt.targetKey? = some bk → born'.contains bk = true ∧ cSlot < born'.length)
        (hB1S : ∀ s0 d0, tSt.targetKey? = some (.inl (s0, d0)) →
          ∃ r ck, irc'.find? (fun (k, _) => k == (s0, d0)) = some ((s0, d0), (r, ck)) ∧
            hSt.targetMkSeed? = some (P.chainKdfSeed ck))
        (hB2S : ∀ r0 d0, tSt.targetKey? = some (.inr (r0, d0)) →
          ∃ r ck, rrc'.find? (fun (k, _) => k == (r0, d0)) = some ((r0, d0), (r, ck)) ∧
            hSt.targetMkSeed? = some (P.chainKdfSeed ck)),
        let res : AuthM5RecvScheduleRes S := (opt, rc', rrc', irc', tSt.mst.mkSaltCache)
        let resE : AuthM5RecvScheduleRes S := (opt, rc',
          (eraseTargetCkM5 tSt.targetKey? { tSt.mst with hyb := { tSt.mst.hyb with base := { tSt.mst.hyb.base with rootRoCache := rrc' } } }).hyb.base.rootRoCache,
          (eraseTargetCkM5 tSt.targetKey? { tSt.mst with idealRootCache := irc' }).idealRootCache, tSt.mst.mkSaltCache)
        𝒟[f1 ((p.tag.finishPure false P res).1,
          ({ mst := (p.tag.finishPure false P res).2, nonB2RootKeys := nonB2', bornKeys := born',
             targetKey? := tSt.targetKey?, forgedSlot := tSt.forgedSlot || fS } : AuthM5SlotTrackState S))] =
        𝒟[f2 (((p.tag.mapHst (eraseTargetCkHyb tSt.targetKey?)).finishPure false P resE).1,
          ({ mst := ((p.tag.mapHst (eraseTargetCkHyb tSt.targetKey?)).finishPure false P resE).2,
             nonB2RootKeys := nonB2', bornKeys := born', targetKey? := tSt.targetKey?,
             targetMkSeed? := hSt.targetMkSeed?, targetMkCache := hSt.targetMkCache,
             halted := false, forgedSlot := tSt.forgedSlot || fS } : AuthM5SlotState S))] := by
      intro opt rc' rrc' irc' nonB2' born' fS hNF hB1 hB2 hNL hSL hB1S hB2S
      have hResEq : (opt, rc',
          (eraseTargetCkM5 tSt.targetKey? { tSt.mst with hyb := { tSt.mst.hyb with base := { tSt.mst.hyb.base with rootRoCache := rrc' } } }).hyb.base.rootRoCache,
          (eraseTargetCkM5 tSt.targetKey? { tSt.mst with idealRootCache := irc' }).idealRootCache, tSt.mst.mkSaltCache) =
          eraseTargetCkRes tSt.targetKey? (opt, rc', rrc', irc', tSt.mst.mkSaltCache) := by
        cases hTk : tSt.targetKey? with | none => rfl | some bk0 => cases bk0 <;> rfl
      dsimp only; rw [hResEq, authM5RecvTag_finishPure_erase]; dsimp only [Prod.map, id]
      have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag (opt, rc', rrc', irc', tSt.mst.mkSaltCache)
      exact hContR _ _ _ {
        mst_eq := rfl, nonB2_eq := rfl, born_eq := rfl, tk_eq := rfl, forged_eq := rfl,
        not_halted := rfl, not_frozen := hNF,
        b1_inv := fun s0 d0 => by rw [hFC.1]; exact hB1 s0 d0,
        b2_inv := fun r0 d0 hc => by rw [hFC.2]; exact hB2 r0 d0 hc,
        tk_none_le := hNL, tk_some_lt := hSL,
        tk_b1_seed := fun s0 d0 h => by rw [hFC.1]; exact hB1S s0 d0 h,
        tk_b2_seed := fun r0 d0 h => by rw [hFC.2]; exact hB2S r0 d0 h }
    have hNotFrzCons : ∀ (bk : BKey S) (mst' : AuthM5State S) (fS : Bool),
        ¬ frozenSlotTrack cSlot {
          mst := mst', nonB2RootKeys := tSt.nonB2RootKeys,
          bornKeys := bk :: tSt.bornKeys, targetKey? := tSt.targetKey?, forgedSlot := tSt.forgedSlot || fS } := by
      intro bk _ _ ⟨_, hM⟩; dsimp only at hM
      cases hTk : tSt.targetKey? with
      | none => rw [hTk] at hM; exact hM
      | some bk0 => cases bk0 with | inl _ => rw [hTk] at hM; exact hM | inr _ => exact hR.not_frozen ⟨(hR.tk_some_lt _ hTk).2, hM⟩
    unfold evalAuthM5SlotTrackRecvSchedule evalAuthM5SlotHaltRecvSchedule; dsimp only
    rw [hR.mst_eq, hR.nonB2_eq, hR.born_eq, hR.tk_eq, hR.forged_eq, hBaseE.1, hBaseE.2, hBaseEq, hMkcE]
    cases p.matchedSess? with
    | some s =>
      dsimp only; cases p.sameEph
      · simp only [Bool.false_eq_true, ↓reduceIte]
        set bk : BKey S := .inl (s.sid, p.dhRatchet)
        cases hBorn : tSt.bornKeys.contains bk
        · have hNoneIrc : tSt.mst.idealRootCache.find? (fun (k, _) => k == (s.sid, p.dhRatchet)) = none := by
            have hIs := hR.b1_inv s.sid p.dhRatchet; rw [hBorn] at hIs
            exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hIs)
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hLenEq : tSt.bornKeys.length = cSlot
          · -- Target birth (B1)
            have hTkNone : tSt.targetKey? = none := by
              cases hTk : tSt.targetKey? with | none => rfl | some bk0 => have := (hR.tk_some_lt bk0 hTk).2; omega
            have hMapNone : p.tag.mapHst (eraseTargetCkHyb none) = p.tag := by cases p.tag <;> rfl
            simp only [beq_iff_eq.mpr hLenEq, ↓reduceIte, beq_self_eq_true, hTkNone, eraseTargetCkM5, hMapNone,
              evalIdealRootCache, hNoneIrc, sampleSlotBirthMkSeed, realCkSeedDist, evalSlotTargetForged, bind_assoc, pure_bind]
            refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ =>
              OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ck _ => ?_
            simp only [Option.getD_some]
            have hEraseNew : eraseTargetCkM5 (some bk)
                (p.tag.finishPure false P (none, tSt.mst.hyb.base.roCache, tSt.mst.hyb.base.rootRoCache,
                  ((s.sid, p.dhRatchet), (r, ck)) :: tSt.mst.idealRootCache, tSt.mst.mkSaltCache)).2 =
                (p.tag.finishPure false P (none, tSt.mst.hyb.base.roCache, tSt.mst.hyb.base.rootRoCache,
                  ((s.sid, p.dhRatchet), (r, [])) :: tSt.mst.idealRootCache, tSt.mst.mkSaltCache)).2 := by
              cases p.tag <;> (simp only [AuthM5RecvTag.finishPure, finishAuthM5RecvOPK, finishAuthM5RecvNoOPK, eraseTargetCkM5, bk]; rw [eraseTargetCkCache_cons_eq, eraseTargetCkCache_eq_of_find?_none _ _ hNoneIrc])
            have hRespEq : (p.tag.finishPure false P (none, tSt.mst.hyb.base.roCache, tSt.mst.hyb.base.rootRoCache,
                  ((s.sid, p.dhRatchet), (r, [])) :: tSt.mst.idealRootCache, tSt.mst.mkSaltCache)).1 =
                (p.tag.finishPure false P (none, tSt.mst.hyb.base.roCache, tSt.mst.hyb.base.rootRoCache,
                  ((s.sid, p.dhRatchet), (r, ck)) :: tSt.mst.idealRootCache, tSt.mst.mkSaltCache)).1 := by cases p.tag <;> rfl
            have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag
              (none, tSt.mst.hyb.base.roCache, tSt.mst.hyb.base.rootRoCache,
                ((s.sid, p.dhRatchet), (r, ck)) :: tSt.mst.idealRootCache, tSt.mst.mkSaltCache)
            rw [hRespEq]; cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg <;>
            · simp only [pure_bind]
              refine hContR _ _ _ {
                mst_eq := hEraseNew.symm, nonB2_eq := rfl, born_eq := rfl, tk_eq := rfl,
                forged_eq := rfl, not_halted := rfl, not_frozen := (fun ⟨_, hM⟩ => hM),
                b1_inv := fun s0 d0 => by
                  rw [hFC.1]; dsimp only
                  by_cases hEq : (s.sid, p.dhRatchet) = (s0, d0)
                  · cases hEq; simp [bk]
                  · simp only [List.find?_cons, beq_false_of_ne hEq, List.contains_cons, bk,
                      beq_false_of_ne (fun h => hEq (Sum.inl.inj h).symm), Bool.false_or, hR.b1_inv s0 d0]
                b2_inv := fun r0 d0 hc => by rw [hFC.2]; dsimp only; simp [bk, hR.b2_inv r0 d0 hc]
                tk_none_le := fun h => (by cases h)
                tk_some_lt := fun bk0 h => by injection h with h'; subst h'; exact ⟨by simp, by simp [hLenEq]⟩
                tk_b1_seed := fun s0 d0 h => by
                  injection h with h'; injection h' with h''; rcases Prod.mk.inj h'' with ⟨rfl, rfl⟩
                  rw [hFC.1]; exact ⟨r, ck, by simp, rfl⟩
                tk_b2_seed := fun _ _ h => by dsimp only [bk] at h; cases h }
          · -- Non-target B1 birth
            have hTkNe : tSt.targetKey? ≠ some bk := fun h => by have hC := (hR.tk_some_lt bk h).1; rw [hBorn] at hC; cases hC
            simp only [beq_false_of_ne hLenEq, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hTkNe]
            rw [evalIdealRootCache_erase_ne tSt.targetKey? s.sid p.dhRatchet hTkNe tSt.mst, bind_map_left]
            simp only [bind_assoc]
            refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => ?_
            rcases x with ⟨⟨rk1, ck1_0⟩, irc'⟩; dsimp only [Prod.map, id]; simp only [pure_bind]
            have hIrcNew : irc' = ((s.sid, p.dhRatchet), (rk1, ck1_0)) :: tSt.mst.idealRootCache := by
              unfold evalIdealRootCache at hx; rw [hNoneIrc] at hx
              simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
              rcases hx with ⟨_, _, _, _, hEq⟩; injection hEq with h1 h2; injection h1 with h11 h12; subst h11; subst h12; exact h2
            exact hFinishNonTarget none tSt.mst.hyb.base.roCache tSt.mst.hyb.base.rootRoCache irc'
              tSt.nonB2RootKeys (bk :: tSt.bornKeys) false (hNotFrzCons bk _ false)
              (fun s0 d0 => by
                rw [hIrcNew]
                by_cases hEq : (s.sid, p.dhRatchet) = (s0, d0)
                · cases hEq; simp [bk]
                · simp only [List.find?_cons, beq_false_of_ne hEq, List.contains_cons, bk,
                    beq_false_of_ne (fun h => hEq (Sum.inl.inj h).symm), Bool.false_or, hR.b1_inv s0 d0])
              (fun r0 d0 hc => by simp [bk, hR.b2_inv r0 d0 hc])
              (fun hNone => by have := hR.tk_none_le hNone; simp; omega)
              (fun bk0 hSome => by obtain ⟨hc, hlt⟩ := hR.tk_some_lt bk0 hSome; exact ⟨by simp only [List.contains_cons, hc, Bool.or_true], by simp; omega⟩)
              (fun s0 d0 hSome => by
                rw [hIrcNew]; have hNe : (s.sid, p.dhRatchet) ≠ (s0, d0) := fun h => hTkNe (by rw [hSome, ← h])
                simp only [List.find?_cons, beq_false_of_ne hNe]; exact hR.tk_b1_seed s0 d0 hSome)
              hR.tk_b2_seed
        · -- Already born B1
          simp only [↓reduceIte]
          by_cases hIsTk : tSt.targetKey? = some bk
          · obtain ⟨r0, ck0, hFind0, hSeed0⟩ := hR.tk_b1_seed s.sid p.dhRatchet hIsTk
            simp only [hIsTk, beq_self_eq_true, ↓reduceIte, evalIdealRootCache, hFind0, pure_bind,
              evalSlotTargetForged, hSeed0, Option.getD_some]
            have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag
              (none, tSt.mst.hyb.base.roCache, tSt.mst.hyb.base.rootRoCache, tSt.mst.idealRootCache, tSt.mst.mkSaltCache)
            have hFin := authM5RecvTag_finishPure_erase P (some bk) p.tag
              (none, tSt.mst.hyb.base.roCache, tSt.mst.hyb.base.rootRoCache, tSt.mst.idealRootCache, tSt.mst.mkSaltCache)
            have hResEq : (none, tSt.mst.hyb.base.roCache, (eraseTargetCkM5 (some bk) tSt.mst).hyb.base.rootRoCache,
                (eraseTargetCkM5 (some bk) tSt.mst).idealRootCache, tSt.mst.mkSaltCache) =
                eraseTargetCkRes (some bk) (none, tSt.mst.hyb.base.roCache, tSt.mst.hyb.base.rootRoCache,
                  tSt.mst.idealRootCache, tSt.mst.mkSaltCache) := rfl
            cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg <;>
            · simp only [pure_bind]; rw [hResEq, hFin]; dsimp only [Prod.map, id]
              exact hContR _ _ _ { hR with
                mst_eq := rfl, nonB2_eq := rfl, born_eq := rfl, tk_eq := rfl, forged_eq := rfl, not_halted := rfl,
                not_frozen := fun ⟨h1, h2⟩ => hR.not_frozen ⟨h1, by rw [hIsTk]; exact h2⟩,
                b1_inv := fun s0 d0 => by rw [hFC.1]; exact hR.b1_inv s0 d0,
                b2_inv := fun r0 d0 hc => by rw [hFC.2]; exact hR.b2_inv r0 d0 hc,
                tk_none_le := fun h => (by cases h),
                tk_some_lt := fun bk0 h => hR.tk_some_lt bk0 (by rw [hIsTk]; exact h),
                tk_b1_seed := fun s0 d0 h => by rw [hFC.1]; dsimp only; rw [← hSeed0]; exact hR.tk_b1_seed s0 d0 (by rw [hIsTk]; exact h),
                tk_b2_seed := fun r0 d0 h => by rw [hFC.2]; dsimp only; rw [← hSeed0]; exact hR.tk_b2_seed r0 d0 (by rw [hIsTk]; exact h) }
          · have hIsSome := hR.b1_inv s.sid p.dhRatchet; rw [hBorn] at hIsSome
            obtain ⟨⟨k0, out0⟩, hFind0⟩ := Option.isSome_iff_exists.mp hIsSome
            simp only [beq_false_of_ne hIsTk, Bool.false_eq_true, ↓reduceIte]
            rw [evalIdealRootCache_erase_ne tSt.targetKey? s.sid p.dhRatchet hIsTk tSt.mst, bind_map_left]
            simp only [evalIdealRootCache, hFind0, pure_bind]; dsimp only [Prod.map, id]
            exact hFinishNonTarget none tSt.mst.hyb.base.roCache tSt.mst.hyb.base.rootRoCache tSt.mst.idealRootCache
              tSt.nonB2RootKeys tSt.bornKeys false hR.not_frozen hR.b1_inv hR.b2_inv hR.tk_none_le hR.tk_some_lt hR.tk_b1_seed hR.tk_b2_seed
      · -- Branch A
        simp only [↓reduceIte]
        have hSameRes : ∀ opt,
            𝒟[f1 ((p.tag.finishPure false P (opt, tSt.mst.hyb.base.roCache, tSt.mst.hyb.base.rootRoCache,
                tSt.mst.idealRootCache, tSt.mst.mkSaltCache)).1,
              ({ mst := (p.tag.finishPure false P (opt, tSt.mst.hyb.base.roCache, tSt.mst.hyb.base.rootRoCache,
                   tSt.mst.idealRootCache, tSt.mst.mkSaltCache)).2,
                 nonB2RootKeys := tSt.nonB2RootKeys, bornKeys := tSt.bornKeys,
                 targetKey? := tSt.targetKey?, forgedSlot := tSt.forgedSlot } : AuthM5SlotTrackState S))] =
            𝒟[f2 (((p.tag.mapHst (eraseTargetCkHyb tSt.targetKey?)).finishPure false P
                (opt, tSt.mst.hyb.base.roCache, (eraseTargetCkM5 tSt.targetKey? tSt.mst).hyb.base.rootRoCache,
                  (eraseTargetCkM5 tSt.targetKey? tSt.mst).idealRootCache, tSt.mst.mkSaltCache)).1,
              ({ mst := ((p.tag.mapHst (eraseTargetCkHyb tSt.targetKey?)).finishPure false P
                   (opt, tSt.mst.hyb.base.roCache, (eraseTargetCkM5 tSt.targetKey? tSt.mst).hyb.base.rootRoCache,
                     (eraseTargetCkM5 tSt.targetKey? tSt.mst).idealRootCache, tSt.mst.mkSaltCache)).2,
                 nonB2RootKeys := tSt.nonB2RootKeys, bornKeys := tSt.bornKeys, targetKey? := tSt.targetKey?,
                 targetMkSeed? := hSt.targetMkSeed?, targetMkCache := hSt.targetMkCache,
                 halted := false, forgedSlot := tSt.forgedSlot } : AuthM5SlotState S))] := fun opt => by
          simpa only [Bool.or_false] using hFinishNonTarget opt tSt.mst.hyb.base.roCache tSt.mst.hyb.base.rootRoCache
            tSt.mst.idealRootCache tSt.nonB2RootKeys tSt.bornKeys false hR.not_frozen hR.b1_inv hR.b2_inv
            hR.tk_none_le hR.tk_some_lt hR.tk_b1_seed hR.tk_b2_seed
        cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => simp only [pure_bind, Bool.or_false]; exact hSameRes none
        | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> (simp only [pure_bind, Bool.or_false]; exact hSameRes _)
    | none =>
      dsimp only; simp only [bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dkp _ => ?_
      rcases dkp with ⟨drKey, roCache'⟩; dsimp only
      cases p.isUncorruptedHonestSender
      · -- Corrupted sender
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hKill : isTargetB2RootKey tSt.targetKey? drKey.rootKey
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hNeTk : tSt.targetKey? ≠ some (.inr (drKey.rootKey, p.dhRatchet)) :=
            fun hEq => by rw [hEq] at hKill; simp [isTargetB2RootKey] at hKill
          rw [evalRootKdfOrRo_erase_ne P tSt.targetKey? drKey.rootKey p.dhRatchet hNeTk tSt.mst, bind_map_left]
          simp only [bind_assoc]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp hrkp => ?_
          obtain ⟨hNotFrz', hRrcInv, hTkB2'⟩ := hNonKillRrc drKey.rootKey p.dhRatchet hKill rkp hrkp
          rcases rkp with ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only [Prod.map, id] at hRrcInv hTkB2' ⊢
          have hCorrRes : ∀ opt,
              𝒟[f1 ((p.tag.finishPure false P (opt, roCache', rootRoCache', tSt.mst.idealRootCache,
                  tSt.mst.mkSaltCache)).1,
                ({ mst := (p.tag.finishPure false P (opt, roCache', rootRoCache', tSt.mst.idealRootCache, tSt.mst.mkSaltCache)).2,
                   nonB2RootKeys := drKey.rootKey :: tSt.nonB2RootKeys, bornKeys := tSt.bornKeys,
                   targetKey? := tSt.targetKey?, forgedSlot := tSt.forgedSlot } : AuthM5SlotTrackState S))] =
              𝒟[f2 (((p.tag.mapHst (eraseTargetCkHyb tSt.targetKey?)).finishPure false P
                  (opt, roCache',
                    (eraseTargetCkM5 tSt.targetKey? { tSt.mst with hyb := { tSt.mst.hyb with base := { tSt.mst.hyb.base with rootRoCache := rootRoCache' } } }).hyb.base.rootRoCache,
                    (eraseTargetCkM5 tSt.targetKey? tSt.mst).idealRootCache, tSt.mst.mkSaltCache)).1,
                ({ mst := ((p.tag.mapHst (eraseTargetCkHyb tSt.targetKey?)).finishPure false P
                    (opt, roCache',
                      (eraseTargetCkM5 tSt.targetKey? { tSt.mst with hyb := { tSt.mst.hyb with base := { tSt.mst.hyb.base with rootRoCache := rootRoCache' } } }).hyb.base.rootRoCache,
                      (eraseTargetCkM5 tSt.targetKey? tSt.mst).idealRootCache, tSt.mst.mkSaltCache)).2,
                   nonB2RootKeys := drKey.rootKey :: tSt.nonB2RootKeys, bornKeys := tSt.bornKeys,
                   targetKey? := tSt.targetKey?, targetMkSeed? := hSt.targetMkSeed?, targetMkCache := hSt.targetMkCache,
                   halted := false, forgedSlot := tSt.forgedSlot } : AuthM5SlotState S))] := fun opt => by
            simpa only [Bool.or_false] using hFinishNonTarget opt roCache' rootRoCache' tSt.mst.idealRootCache
              (drKey.rootKey :: tSt.nonB2RootKeys) tSt.bornKeys false hNotFrz' hR.b1_inv hRrcInv
              hR.tk_none_le hR.tk_some_lt hR.tk_b1_seed hTkB2'
          cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [pure_bind, Bool.or_false]; exact hCorrRes none
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩; dsimp only
            cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt with
            | none => simp only [pure_bind, Bool.or_false]; exact hCorrRes none
            | some pt => simp only [pure_bind, Bool.or_false]; exact hCorrRes (some (drKey, rk1, P.chainKdfNext ck1_0, pt))
        · -- Corrupted-sender kill event
          simp only [↓reduceIte, pure_bind]
          rcases (slotBase_isTargetB2RootKey_eq_true_iff _ _).mp hKill with ⟨dh0, hTk0⟩
          have hLt0 : cSlot < tSt.bornKeys.length := (hR.tk_some_lt _ hTk0).2
          have hStepFrz : ∀ rkp : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes),
              𝒟[(match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
                  | none => pure ((none, roCache', rkp.2, tSt.mst.idealRootCache, tSt.mst.mkSaltCache),
                      drKey.rootKey :: tSt.nonB2RootKeys, tSt.bornKeys, tSt.targetKey?, false)
                  | some (_, spqrSalt?) =>
                    match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed rkp.1.2) spqrSalt?) p.ad p.msg.aeadCt with
                    | none => pure ((none, roCache', rkp.2, tSt.mst.idealRootCache, tSt.mst.mkSaltCache),
                        drKey.rootKey :: tSt.nonB2RootKeys, tSt.bornKeys, tSt.targetKey?, false)
                    | some pt => pure ((some (drKey, rkp.1.1, P.chainKdfNext rkp.1.2, pt),
                        roCache', rkp.2, tSt.mst.idealRootCache, tSt.mst.mkSaltCache),
                        drKey.rootKey :: tSt.nonB2RootKeys, tSt.bornKeys, tSt.targetKey?, false)) >>= fun r =>
                f1 ((p.tag.finishPure false P r.1).1,
                  { mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1,
                    bornKeys := r.2.2.1, targetKey? := r.2.2.2.1, forgedSlot := tSt.forgedSlot || r.2.2.2.2 })] =
              𝒟[f2 (.noneResp, hKillSt)] := fun rkp => by
            have hCall : ∀ opt, 𝒟[f1 ((p.tag.finishPure false P (opt, roCache', rkp.2, tSt.mst.idealRootCache,
                tSt.mst.mkSaltCache)).1,
                { mst := (p.tag.finishPure false P (opt, roCache', rkp.2, tSt.mst.idealRootCache, tSt.mst.mkSaltCache)).2,
                  nonB2RootKeys := drKey.rootKey :: tSt.nonB2RootKeys, bornKeys := tSt.bornKeys,
                  targetKey? := tSt.targetKey?, forgedSlot := tSt.forgedSlot })] = 𝒟[f2 (.noneResp, hKillSt)] :=
              fun opt => hContF _ .noneResp _ hKillSt ⟨hLt0, by dsimp only; rw [hTk0]; simp⟩ rfl hR.forged_eq.symm
            cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none => simp only [pure_bind, Bool.or_false]; exact hCall none
            | some sp =>
              rcases sp with ⟨_, _⟩; dsimp only
              cases P.aeadDec _ _ _ <;> (simp only [pure_bind, Bool.or_false]; exact hCall _)
          rw [OracleComp.evalDist_bind_congr_of_support _ _ _ (fun rkp _ => hStepFrz rkp),
              OracleComp.evalDist_bind_const]
      · -- Uncorrupted honest sender (Branch B2)
        simp only [↓reduceIte]
        cases hInNonB2 : tSt.nonB2RootKeys.contains drKey.rootKey
        · simp only [Bool.false_eq_true, ↓reduceIte]
          set bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
          cases hBorn : tSt.bornKeys.contains bk
          · have hNoneRrc : tSt.mst.hyb.base.rootRoCache.find? (fun (k, _) => k == (drKey.rootKey, p.dhRatchet)) = none := by
              have hIs := hR.b2_inv drKey.rootKey p.dhRatchet hInNonB2; rw [hBorn] at hIs
              exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hIs)
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hLenEq : tSt.bornKeys.length = cSlot
            · -- Target birth (B2)
              have hTkNone : tSt.targetKey? = none := by
                cases hTk : tSt.targetKey? with | none => rfl | some bk0 => have := (hR.tk_some_lt bk0 hTk).2; omega
              have hMapNone : p.tag.mapHst (eraseTargetCkHyb none) = p.tag := by cases p.tag <;> rfl
              simp only [beq_iff_eq.mpr hLenEq, ↓reduceIte, beq_self_eq_true, hTkNone, eraseTargetCkM5, hMapNone,
                evalRootKdfOrRo, Bool.not_true, Bool.false_eq_true, hNoneRrc, sampleSlotBirthMkSeed,
                realCkSeedDist, evalSlotTargetForged, bind_assoc, pure_bind]
              refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ =>
                OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ck _ => ?_
              simp only [Option.getD_some]
              have hEraseNew : eraseTargetCkM5 (some bk)
                  (p.tag.finishPure false P (none, roCache',
                    ((drKey.rootKey, p.dhRatchet), (r, ck)) :: tSt.mst.hyb.base.rootRoCache,
                    tSt.mst.idealRootCache, tSt.mst.mkSaltCache)).2 =
                  (p.tag.finishPure false P (none, roCache',
                    ((drKey.rootKey, p.dhRatchet), (r, [])) :: tSt.mst.hyb.base.rootRoCache,
                    tSt.mst.idealRootCache, tSt.mst.mkSaltCache)).2 := by
                cases p.tag <;> (simp only [AuthM5RecvTag.finishPure, finishAuthM5RecvOPK, finishAuthM5RecvNoOPK, eraseTargetCkM5, bk]; rw [eraseTargetCkCache_cons_eq, eraseTargetCkCache_eq_of_find?_none _ _ hNoneRrc])
              have hRespEq : (p.tag.finishPure false P (none, roCache',
                    ((drKey.rootKey, p.dhRatchet), (r, [])) :: tSt.mst.hyb.base.rootRoCache,
                    tSt.mst.idealRootCache, tSt.mst.mkSaltCache)).1 =
                  (p.tag.finishPure false P (none, roCache',
                    ((drKey.rootKey, p.dhRatchet), (r, ck)) :: tSt.mst.hyb.base.rootRoCache,
                    tSt.mst.idealRootCache, tSt.mst.mkSaltCache)).1 := by cases p.tag <;> rfl
              have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag
                (none, roCache', ((drKey.rootKey, p.dhRatchet), (r, ck)) :: tSt.mst.hyb.base.rootRoCache,
                  tSt.mst.idealRootCache, tSt.mst.mkSaltCache)
              rw [hRespEq]; cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg <;>
              · simp only [pure_bind]
                refine hContR _ _ _ {
                  mst_eq := hEraseNew.symm, nonB2_eq := rfl, born_eq := rfl, tk_eq := rfl,
                  forged_eq := rfl, not_halted := rfl,
                  not_frozen := (fun ⟨_, hM⟩ => by dsimp only [bk] at hM; rw [hInNonB2] at hM; cases hM),
                  b1_inv := fun s0 d0 => by rw [hFC.1]; dsimp only; simp [bk, hR.b1_inv s0 d0]
                  b2_inv := fun r0 d0 hc => by
                    rw [hFC.2]; dsimp only
                    by_cases hEq : (drKey.rootKey, p.dhRatchet) = (r0, d0)
                    · cases hEq; simp [bk]
                    · simp only [List.find?_cons, beq_false_of_ne hEq, List.contains_cons, bk,
                        beq_false_of_ne (fun h => hEq (Sum.inr.inj h).symm), Bool.false_or, hR.b2_inv r0 d0 hc]
                  tk_none_le := fun h => (by cases h)
                  tk_some_lt := fun bk0 h => by injection h with h'; subst h'; exact ⟨by simp, by simp [hLenEq]⟩
                  tk_b1_seed := fun _ _ h => by dsimp only [bk] at h; cases h
                  tk_b2_seed := fun r0 d0 h => by
                    injection h with h'; injection h' with h''; rcases Prod.mk.inj h'' with ⟨rfl, rfl⟩
                    rw [hFC.2]; exact ⟨r, ck, by simp, rfl⟩ }
            · -- Non-target B2 birth
              have hTkNe : tSt.targetKey? ≠ some bk := fun h => by have hC := (hR.tk_some_lt bk h).1; rw [hBorn] at hC; cases hC
              simp only [beq_false_of_ne hLenEq, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hTkNe]
              rw [evalRootKdfOrRo_erase_ne P tSt.targetKey? drKey.rootKey p.dhRatchet hTkNe tSt.mst, bind_map_left]
              simp only [bind_assoc]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => ?_
              rcases x with ⟨⟨rk1, ck1_0⟩, rrc'⟩; dsimp only [Prod.map, id]; simp only [pure_bind]
              have hRrcNew : rrc' = ((drKey.rootKey, p.dhRatchet), (rk1, ck1_0)) :: tSt.mst.hyb.base.rootRoCache :=
                evalRootKdfOrRo_true_none_cons P tSt.mst.hyb.base.rootRoCache drKey.rootKey p.dhRatchet hNoneRrc ((rk1, ck1_0), rrc') hx
              exact hFinishNonTarget none roCache' rrc' tSt.mst.idealRootCache tSt.nonB2RootKeys (bk :: tSt.bornKeys) false
                (hNotFrzCons bk _ false)
                (fun s0 d0 => by simp [bk, hR.b1_inv s0 d0])
                (fun r0 d0 hc => by
                  rw [hRrcNew]
                  by_cases hEq : (drKey.rootKey, p.dhRatchet) = (r0, d0)
                  · cases hEq; simp [bk]
                  · simp only [List.find?_cons, beq_false_of_ne hEq, List.contains_cons, bk,
                      beq_false_of_ne (fun h => hEq (Sum.inr.inj h).symm), Bool.false_or, hR.b2_inv r0 d0 hc])
                (fun hNone => by have := hR.tk_none_le hNone; simp; omega)
                (fun bk0 hSome => by obtain ⟨hc, hlt⟩ := hR.tk_some_lt bk0 hSome; exact ⟨by simp only [List.contains_cons, hc, Bool.or_true], by simp; omega⟩)
                hR.tk_b1_seed
                (fun r0 d0 hSome => by
                  rw [hRrcNew]; have hNe : (drKey.rootKey, p.dhRatchet) ≠ (r0, d0) := fun h => hTkNe (by rw [hSome, ← h])
                  simp only [List.find?_cons, beq_false_of_ne hNe]; exact hR.tk_b2_seed r0 d0 hSome)
          · -- Already born B2
            simp only [↓reduceIte]
            by_cases hIsTk : tSt.targetKey? = some bk
            · obtain ⟨r0, ck0, hFind0, hSeed0⟩ := hR.tk_b2_seed drKey.rootKey p.dhRatchet hIsTk
              simp only [hIsTk, beq_self_eq_true, ↓reduceIte, evalRootKdfOrRo, Bool.not_true,
                Bool.false_eq_true, hFind0, pure_bind, evalSlotTargetForged, hSeed0, Option.getD_some]
              have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag
                (none, roCache', tSt.mst.hyb.base.rootRoCache, tSt.mst.idealRootCache, tSt.mst.mkSaltCache)
              have hFin := authM5RecvTag_finishPure_erase P (some bk) p.tag
                (none, roCache', tSt.mst.hyb.base.rootRoCache, tSt.mst.idealRootCache, tSt.mst.mkSaltCache)
              have hResEq : (none, roCache', (eraseTargetCkM5 (some bk) tSt.mst).hyb.base.rootRoCache,
                  (eraseTargetCkM5 (some bk) tSt.mst).idealRootCache, tSt.mst.mkSaltCache) =
                  eraseTargetCkRes (some bk) (none, roCache', tSt.mst.hyb.base.rootRoCache,
                    tSt.mst.idealRootCache, tSt.mst.mkSaltCache) := rfl
              cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg <;>
              · simp only [pure_bind]; rw [hResEq, hFin]; dsimp only [Prod.map, id]
                exact hContR _ _ _ { hR with
                  mst_eq := rfl, nonB2_eq := rfl, born_eq := rfl, tk_eq := rfl, forged_eq := rfl, not_halted := rfl,
                  not_frozen := fun ⟨h1, h2⟩ => hR.not_frozen ⟨h1, by rw [hIsTk]; exact h2⟩,
                  b1_inv := fun s0 d0 => by rw [hFC.1]; exact hR.b1_inv s0 d0,
                  b2_inv := fun r0 d0 hc => by rw [hFC.2]; exact hR.b2_inv r0 d0 hc,
                  tk_none_le := fun h => (by cases h),
                  tk_some_lt := fun bk0 h => hR.tk_some_lt bk0 (by rw [hIsTk]; exact h),
                  tk_b1_seed := fun s0 d0 h => by rw [hFC.1]; dsimp only; rw [← hSeed0]; exact hR.tk_b1_seed s0 d0 (by rw [hIsTk]; exact h),
                  tk_b2_seed := fun r0 d0 h => by rw [hFC.2]; dsimp only; rw [← hSeed0]; exact hR.tk_b2_seed r0 d0 (by rw [hIsTk]; exact h) }
            · have hIsSome := hR.b2_inv drKey.rootKey p.dhRatchet hInNonB2; rw [hBorn] at hIsSome
              obtain ⟨⟨k0, out0⟩, hFind0⟩ := Option.isSome_iff_exists.mp hIsSome
              simp only [beq_false_of_ne hIsTk, Bool.false_eq_true, ↓reduceIte]
              rw [evalRootKdfOrRo_erase_ne P tSt.targetKey? drKey.rootKey p.dhRatchet hIsTk tSt.mst, bind_map_left]
              simp only [evalRootKdfOrRo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hFind0, pure_bind]; dsimp only [Prod.map, id]
              exact hFinishNonTarget none roCache' tSt.mst.hyb.base.rootRoCache tSt.mst.idealRootCache
                tSt.nonB2RootKeys tSt.bornKeys false hR.not_frozen hR.b1_inv hR.b2_inv hR.tk_none_le hR.tk_some_lt hR.tk_b1_seed hR.tk_b2_seed
        · -- `drKey.rootKey ∈ nonB2RootKeys`
          simp only [↓reduceIte]
          have hNeTk : tSt.targetKey? ≠ some (.inr (drKey.rootKey, p.dhRatchet)) := fun hTk =>
            hR.not_frozen ⟨(hR.tk_some_lt _ hTk).2, by rw [hTk]; exact hInNonB2⟩
          rw [evalRootKdfOrRo_erase_ne P tSt.targetKey? drKey.rootKey p.dhRatchet hNeTk tSt.mst, bind_map_left]
          simp only [bind_assoc]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => ?_
          rcases x with ⟨⟨rk1, ck1_0⟩, rrc'⟩; dsimp only [Prod.map, id]; simp only [pure_bind]
          exact hFinishNonTarget none roCache' rrc' tSt.mst.idealRootCache tSt.nonB2RootKeys tSt.bornKeys false hR.not_frozen hR.b1_inv
            (fun r0 d0 hc => by
              have hNeRk : drKey.rootKey ≠ r0 := fun h => by rw [h, hc] at hInNonB2; cases hInNonB2
              rw [evalRootKdfOrRo_true_find?_ne P tSt.mst.hyb.base.rootRoCache drKey.rootKey p.dhRatchet r0 d0
                (fun h => hNeRk (congrArg Prod.fst h)) ((rk1, ck1_0), rrc') hx]; exact hR.b2_inv r0 d0 hc)
            hR.tk_none_le hR.tk_some_lt hR.tk_b1_seed
            (fun r0 d0 hTk => by
              have hNeRk : drKey.rootKey ≠ r0 := fun h => by
                subst h; exact hR.not_frozen ⟨(hR.tk_some_lt _ hTk).2, by rw [hTk]; exact hInNonB2⟩
              rw [evalRootKdfOrRo_true_find?_ne P tSt.mst.hyb.base.rootRoCache drKey.rootKey p.dhRatchet r0 d0
                (fun h => hNeRk (congrArg Prod.fst h)) ((rk1, ck1_0), rrc') hx]; exact hR.tk_b2_seed r0 d0 hTk)
  unfold authM5SlotTrackStep authM5SlotHaltStep
  simp only [hR.not_halted, Bool.false_eq_true, ↓reduceIte]
  have hOtherStep :
      (¬ isAuthSendQuery (.inr gq) ∧ ¬ isAuthRecvQuery (.inr gq) ∧ ∀ rk dh, gq ≠ AuthQuery.roRootQuery rk dh) →
      𝒟[(authM5Step .g4_fn false S P gq tSt.mst >>= fun x => pure (x.1, { tSt with mst := x.2 })) >>= f1] =
      𝒟[(authM5Step .g4_fn false S P gq hSt.mst >>= fun x => pure (x.1, { hSt with mst := x.2, halted := false })) >>= f2] := by
    intro hOth
    rw [hR.mst_eq, authM5Step_other_erase P tSt.targetKey? _ tSt.mst hOth, bind_map_left, bind_assoc, bind_assoc]
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => ?_
    simp only [pure_bind]; dsimp only [Prod.map]
    obtain ⟨hIrc, hRrc⟩ := authM5Step_other_preserves_caches P _ tSt.mst hOth x hx
    exact hContR x.1 _ _ { hR with
      mst_eq := rfl, not_halted := rfl,
      b1_inv := fun s0 d0 => by rw [hIrc]; exact hR.b1_inv s0 d0,
      b2_inv := fun r0 d0 hc => by rw [hRrc]; exact hR.b2_inv r0 d0 hc,
      tk_b1_seed := fun s0 d0 h => by rw [hIrc]; exact hR.tk_b1_seed s0 d0 h,
      tk_b2_seed := fun r0 d0 h => by rw [hRrc]; exact hR.tk_b2_seed r0 d0 h }
  cases gq with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split
    · simp only [pure_bind]; exact hContR .noneResp tSt hSt hR
    · exact hSendHelper _ u bundle m0 m1
  | recvOPK k j o msg =>
    dsimp only
    have hP' := prepareAuthM5RecvOPKPure_erase P tSt.targetKey? k j o msg tSt.mst
    rw [← hR.mst_eq] at hP'; rw [hP']
    cases hP : prepareAuthM5RecvOPKPure false P k j o msg tSt.mst with
    | none => simp only [Option.map_none, pure_bind]; exact hContR .noneResp tSt hSt hR
    | some p => simp only [Option.map_some]; exact hRecvHelper p (slotBase_prepareAuthM5RecvOPKPure_hstDec_base P k j o msg tSt.mst p hP)
  | recvNoOPK k j l msg =>
    dsimp only
    have hP' := prepareAuthM5RecvNoOPKPure_erase P tSt.targetKey? k j l msg tSt.mst
    rw [← hR.mst_eq] at hP'; rw [hP']
    cases hP : prepareAuthM5RecvNoOPKPure false P k j l msg tSt.mst with
    | none => simp only [Option.map_none, pure_bind]; exact hContR .noneResp tSt hSt hR
    | some p => simp only [Option.map_some]; exact hRecvHelper p (slotBase_prepareAuthM5RecvNoOPKPure_hstDec_base P k j l msg tSt.mst p hP)
  | roRootQuery rk dh =>
    dsimp only; rw [hR.tk_eq]
    cases hKill : isTargetB2RootKey tSt.targetKey? rk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hNeTk : tSt.targetKey? ≠ some (.inr (rk, dh)) := fun hEq => by rw [hEq] at hKill; simp [isTargetB2RootKey] at hKill
      unfold authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
        StateT.run_get, pure_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc]
      rw [hR.mst_eq, evalRootKdfOrRo_erase_ne P tSt.targetKey? rk dh hNeTk tSt.mst, bind_map_left]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp hrkp => ?_
      obtain ⟨hNotFrz', hRrcInv, hTkB2'⟩ := hNonKillRrc rk dh hKill rkp hrkp
      rcases rkp with ⟨⟨_, _⟩, _⟩; dsimp only [Prod.map, id] at hRrcInv hTkB2' ⊢
      exact hContR _ _ _ { hR with
        mst_eq := by cases hTk : tSt.targetKey? with | none => rfl | some bk0 => cases bk0 <;> rfl
        nonB2_eq := by rw [hR.nonB2_eq], tk_eq := rfl, not_halted := rfl,
        not_frozen := hNotFrz', b2_inv := hRrcInv, tk_b2_seed := hTkB2' }
    · simp only [↓reduceIte, pure_bind, bind_assoc]
      rcases (slotBase_isTargetB2RootKey_eq_true_iff _ _).mp hKill with ⟨dh0, hTk0⟩
      have hLt0 : cSlot < tSt.bornKeys.length := (hR.tk_some_lt _ hTk0).2
      rw [OracleComp.evalDist_bind_congr_of_support _ _ _ (fun x _ =>
        hContF x.1 .noneResp { tSt with mst := x.2, nonB2RootKeys := rk :: tSt.nonB2RootKeys }
          { hSt with targetKey? := tSt.targetKey?, halted := true } ⟨hLt0, by dsimp only; rw [hTk0]; simp⟩ rfl hR.forged_eq.symm),
        OracleComp.evalDist_bind_const]
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    dsimp only; exact hOtherStep ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery], by intro _ _ h; cases h⟩

/-! ## Section 5: Branching one-shot deferred sampling (`evalDist_slotEager_eq_slotHalt`) -/

/-- Branching one-shot deferred sampling: allows a single query step to transition `used` from
    `false` to `true` on some random outcomes while staying `false` on others. -/
theorem evalDist_defer_once_branch_m5 {ι α St C : Type}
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
      ∀ (f : C → QSpec.Range gq × St → ProbComp Bool) (g : QSpec.Range gq × St → ProbComp Bool),
        (∀ x, Inv x.2 → used x.2 = false → 𝒟[D >>= fun c => f c x] = 𝒟[g x]) →
        (∀ c x, Inv x.2 → used x.2 = true → 𝒟[f c x] = 𝒟[g x]) →
        𝒟[D >>= fun c => (eager c gq).run st >>= f c] = 𝒟[(lazy gq).run st >>= g])
    (oa : OracleComp (unifSpec + QSpec) α)
    (obs : α × St → ProbComp Bool) :
    let fullE := fun c =>
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + eager c
    let fullL :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + lazy
    (∀ st, Inv st → used st = true → ∀ c,
      𝒟[(simulateQ (fullE c) oa).run st >>= obs] = 𝒟[(simulateQ fullL oa).run st >>= obs]) ∧
    (∀ st, Inv st → used st = false →
      𝒟[D >>= fun c => (simulateQ (fullE c) oa).run st >>= obs] =
        𝒟[(simulateQ fullL oa).run st >>= obs]) := by
  intro fullE fullL
  induction oa using OracleComp.inductionOn with
  | pure a =>
    constructor
    · intro st _ _ c; simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    · intro st _ _
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact OracleComp.evalDist_bind_const D _
  | query_bind q mx ih =>
    constructor
    · intro st hInv hU c
      rcases q with uq | gq
      · simp only [fullE, fullL, simulateQ_bind, StateT.run_bind, bind_assoc]
        simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
          OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
          StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, bind_assoc, pure_bind]
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun u _ => (ih u).1 st hInv hU c)
      · obtain ⟨hEq, hSupp⟩ := hUsedStep c gq st hInv hU
        simp only [fullE, fullL, simulateQ_bind, StateT.run_bind, bind_assoc]
        simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
          OracleQuery.cont_mk, OracleQuery.input_mk, id_map, hEq]
        exact OracleComp.evalDist_bind_congr_of_support ((lazy gq).run st) _ _ (fun x hx => by
          obtain ⟨hIx, hUx⟩ := hSupp x hx; exact (ih x.1).1 x.2 hIx hUx c)
    · intro st hInv hU
      rcases q with uq | gq
      · simp only [fullE, fullL, simulateQ_bind, StateT.run_bind, bind_assoc]
        simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
          OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
          StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, bind_assoc, pure_bind]
        rw [OracleComp.evalDist_bind_bind_swap D]
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun u _ => (ih u).2 st hInv hU)
      · simp only [fullE, fullL, simulateQ_bind, StateT.run_bind, bind_assoc]
        simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
          OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
        exact hUnusedStep gq st hInv hU
          (fun c x => (simulateQ (fullE c) (mx x.1)).run x.2 >>= obs)
          (fun x => (simulateQ fullL (mx x.1)).run x.2 >>= obs)
          (fun x hIx hUx => (ih x.1).2 x.2 hIx hUx)
          (fun c x hIx hUx => (ih x.1).1 x.2 hIx hUx c)

/-- Pulling a target-slot `mkSeed` sample `D` to the front of `runAuthM5SlotHalt` preserves
    `evalDist` identically (shared by `ckRecv` real/ideal and `mkRecv` real). -/
theorem evalDist_slotEager_eq_slotHalt (D : ProbComp Bytes) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (cSlot : Nat) :
    𝒟[D >>= fun ms => runAuthM5SlotHalt (.eagerMkSeed ms) S P A cSlot] =
      𝒟[runAuthM5SlotHalt (.sampleMkSeed D) S P A cSlot] := by
  unfold runAuthM5SlotHalt
  rw [OracleComp.evalDist_bind_bind_swap D ($ᵗ Bool)]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  let used : AuthM5SlotState S → Bool := fun sSt => sSt.targetKey?.isSome
  let Inv : AuthM5SlotState S → Prop := fun sSt =>
    (sSt.targetKey? = none → sSt.bornKeys.length ≤ cSlot) ∧
    (sSt.targetKey?.isSome = true → cSlot < sSt.bornKeys.length)
  have hInvRecv : ∀ (mode : SlotTargetMode) (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S),
      Inv sSt →
      ∀ r ∈ support (evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p),
        match r with
        | none => True
        | some (_, _, born', tk', _, _, _) =>
          (tk' = none → born'.length ≤ cSlot) ∧
          (tk'.isSome = true → cSlot < born'.length) ∧
          (sSt.targetKey?.isSome = true → tk'.isSome = true) := by
    intro mode sSt p ⟨hNone, hSome⟩ r hr
    unfold evalAuthM5SlotHaltRecvSchedule at hr; dsimp only at hr
    cases hM : p.matchedSess? with
    | some s =>
      rw [hM] at hr; dsimp only at hr; cases hSE : p.sameEph
      · rw [hSE] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
        cases hB : sSt.bornKeys.contains (.inl (s.sid, p.dhRatchet))
        · rw [hB] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
          by_cases hL : sSt.bornKeys.length = cSlot
          · simp only [beq_iff_eq.mpr hL, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
                Set.mem_singleton_iff] at hr
            rcases hr with ⟨_, _, _, _, _, _, rfl⟩; exact ⟨fun h => (by cases h), fun _ => by simp; omega, fun _ => rfl⟩
          · simp only [beq_false_of_ne hL, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind,
                support_pure, Set.mem_singleton_iff] at hr
            rcases hr with ⟨_, _, rfl⟩; exact ⟨fun h => by have := hNone h; simp; omega, fun h => by have := hSome h; simp; omega, id⟩
        · rw [hB] at hr; simp only [↓reduceIte] at hr
          split at hr <;> (simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr; rcases hr with ⟨_, _, rfl⟩; exact ⟨hNone, hSome, id⟩)
      · rw [hSE] at hr; simp only [↓reduceIte] at hr
        cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hNone, hSome, id⟩
        | some sp => rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
                     split at hr <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hNone, hSome, id⟩)
    | none =>
      rw [hM] at hr; dsimp only at hr; simp only [MonadAttach.mem_support_bind] at hr
      rcases hr with ⟨dkp, _, hr⟩; cases hU : p.isUncorruptedHonestSender
      · rw [hU] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
        split at hr; · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; trivial
        simp only [MonadAttach.mem_support_bind] at hr; rcases hr with ⟨_, _, hr⟩
        cases hSp : P.spqrInitRecv dkp.1.pqrKey p.msg.pqRatchetMsg with
        | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hNone, hSome, id⟩
        | some sp => rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
                     cases hD : P.aeadDec _ _ _ <;> (rw [hD] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hNone, hSome, id⟩)
      · rw [hU] at hr; simp only [↓reduceIte] at hr
        cases hC : sSt.nonB2RootKeys.contains dkp.1.rootKey
        · rw [hC] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
          cases hB : sSt.bornKeys.contains (.inr (dkp.1.rootKey, p.dhRatchet))
          · rw [hB] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
            by_cases hL : sSt.bornKeys.length = cSlot
            · simp only [beq_iff_eq.mpr hL, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
                  Set.mem_singleton_iff] at hr
              rcases hr with ⟨_, _, _, _, _, _, rfl⟩; exact ⟨fun h => (by cases h), fun _ => by simp; omega, fun _ => rfl⟩
            · simp only [beq_false_of_ne hL, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind,
                  support_pure, Set.mem_singleton_iff] at hr
              rcases hr with ⟨_, _, rfl⟩; exact ⟨fun h => by have := hNone h; simp; omega, fun h => by have := hSome h; simp; omega, id⟩
          · rw [hB] at hr; simp only [↓reduceIte] at hr
            split at hr <;> (simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr; rcases hr with ⟨_, _, rfl⟩; exact ⟨hNone, hSome, id⟩)
        · rw [hC] at hr; simp only [↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨_, _, rfl⟩; exact ⟨hNone, hSome, id⟩
  have hStepUsed : ∀ ms gq sSt, Inv sSt → used sSt = true →
      authM5SlotHaltStep (.eagerMkSeed ms) S P cSlot gq sSt =
        authM5SlotHaltStep (.sampleMkSeed D) S P cSlot gq sSt ∧
      ∀ x ∈ support (authM5SlotHaltStep (.sampleMkSeed D) S P cSlot gq sSt),
        Inv x.2 ∧ used x.2 = true := by
    intro ms gq sSt hI hU
    have hLenNe : (sSt.bornKeys.length == cSlot) = false := beq_false_of_ne (Nat.ne_of_gt (hI.2 hU))
    have hRecvEq : ∀ p : PreparedAuthM5Recv S,
        evalAuthM5SlotHaltRecvSchedule P (.eagerMkSeed ms) cSlot sSt p =
          evalAuthM5SlotHaltRecvSchedule P (.sampleMkSeed D) cSlot sSt p := by
      intro p; unfold evalAuthM5SlotHaltRecvSchedule; dsimp only
      cases p.matchedSess? with
      | some s =>
        dsimp only
        cases p.sameEph
        · simp only [Bool.false_eq_true, ↓reduceIte, hLenNe]
          cases sSt.bornKeys.contains (.inl (s.sid, p.dhRatchet)) <;> simp [evalSlotTargetForged]
        · rfl
      | none =>
        dsimp only
        refine bind_congr fun dkp => ?_
        cases p.isUncorruptedHonestSender
        · rfl
        · simp only [↓reduceIte, hLenNe]
          cases sSt.nonB2RootKeys.contains dkp.1.rootKey
          · cases sSt.bornKeys.contains (.inr (dkp.1.rootKey, p.dhRatchet)) <;> simp [evalSlotTargetForged]
          · rfl
    let runRecv (mode : SlotTargetMode) (p? : Option (PreparedAuthM5Recv S)) :
        ProbComp (AuthResponse × AuthM5SlotState S) :=
      match p? with
      | none => pure (AuthResponse.noneResp, sSt)
      | some p => evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p >>= fun res? =>
        match res? with
        | none => pure (AuthResponse.noneResp, { sSt with halted := true })
        | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
          pure ((p.tag.finishPure false P schedRes).1, {
            mst := (p.tag.finishPure false P schedRes).2, nonB2RootKeys := nonB2', bornKeys := born',
            targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
            halted := false, forgedSlot := sSt.forgedSlot || fS })
    have hRecvDone : ∀ (p? : Option (PreparedAuthM5Recv S)),
        runRecv (.eagerMkSeed ms) p? = runRecv (.sampleMkSeed D) p? ∧
        ∀ x ∈ support (runRecv (.sampleMkSeed D) p?), Inv x.2 ∧ used x.2 = true := by
      intro p?; cases p? with
      | none => exact ⟨rfl, fun x hx => by simp only [runRecv, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩⟩
      | some p =>
        refine ⟨by dsimp only [runRecv]; rw [hRecvEq p], fun x hx => ?_⟩
        dsimp only [runRecv] at hx; rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨r?, hr?, hx⟩
        have hIR := hInvRecv (.sampleMkSeed D) sSt p hI r? hr?
        cases r? with
        | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
        | some r => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨⟨hIR.1, hIR.2.1⟩, hIR.2.2 hU⟩
    unfold authM5SlotHaltStep
    by_cases hH : sSt.halted
    · refine ⟨by simp only [hH, ↓reduceIte], fun x hx => ?_⟩
      simp only [hH, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
    · simp only [Bool.eq_false_iff.mpr hH, Bool.false_eq_true, ↓reduceIte]
      cases gq with
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        refine ⟨rfl, fun x hx => ?_⟩
        dsimp only at hx; split at hx
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
        · rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, _, hx⟩
          cases p? with
          | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
          | some p =>
            dsimp only at hx; split at hx
            · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
            · rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
              simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
      | recvOPK k j o msg => dsimp only; exact hRecvDone (prepareAuthM5RecvOPKPure false P k j o msg sSt.mst)
      | recvNoOPK k j l msg => dsimp only; exact hRecvDone (prepareAuthM5RecvNoOPKPure false P k j l msg sSt.mst)
      | roRootQuery rk dh =>
        refine ⟨rfl, fun x hx => ?_⟩
        dsimp only at hx; split at hx
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
        · rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
          simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | revealDhSecrets =>
        refine ⟨rfl, fun x hx => ?_⟩
        dsimp only at hx; rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
        simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
  have hMain := evalDist_defer_once_branch_m5 D used Inv
    (fun ms q => StateT.mk (authM5SlotHaltStep (.eagerMkSeed ms) S P cSlot q))
    (fun q => StateT.mk (authM5SlotHaltStep (.sampleMkSeed D) S P cSlot q))
    (fun ms gq sSt hI hU => by simp only [StateT.run_mk]; exact hStepUsed ms gq sSt hI hU)
    (fun gq sSt hI hU f g hF hT => by
      simp only [StateT.run_mk]
      have hTkNone : sSt.targetKey? = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hU)
      have hNoChange : ∀ (m : ProbComp ((authSpec S).Range gq × AuthM5SlotState S)),
          (∀ c, authM5SlotHaltStep (.eagerMkSeed c) S P cSlot gq sSt = m) →
          authM5SlotHaltStep (.sampleMkSeed D) S P cSlot gq sSt = m →
          (∀ x ∈ support m, Inv x.2 ∧ used x.2 = false) →
          𝒟[D >>= fun c => authM5SlotHaltStep (.eagerMkSeed c) S P cSlot gq sSt >>= f c] =
          𝒟[authM5SlotHaltStep (.sampleMkSeed D) S P cSlot gq sSt >>= g] := by
        intro m hE hL hSupp; simp only [hE, hL]; rw [OracleComp.evalDist_bind_bind_swap D m]
        exact OracleComp.evalDist_bind_congr_of_support m _ _ (fun x hx => by obtain ⟨hIx, hUx⟩ := hSupp x hx; exact hF x hIx hUx)
      have hRecvUnused : ∀ (p : PreparedAuthM5Recv S),
          𝒟[D >>= fun ms =>
              (evalAuthM5SlotHaltRecvSchedule P (.eagerMkSeed ms) cSlot sSt p >>= fun res? =>
                match res? with
                | none => pure (.noneResp, { sSt with halted := true })
                | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
                  let (resp, mst') := p.tag.finishPure false P schedRes
                  pure (resp, ({
                    mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
                    targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
                    halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S))) >>= f ms] =
          𝒟[(evalAuthM5SlotHaltRecvSchedule P (.sampleMkSeed D) cSlot sSt p >>= fun res? =>
                match res? with
                | none => pure (.noneResp, { sSt with halted := true })
                | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
                  let (resp, mst') := p.tag.finishPure false P schedRes
                  pure (resp, ({
                    mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
                    targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
                    halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S))) >>= g] := by
        intro p; unfold evalAuthM5SlotHaltRecvSchedule; dsimp only
        have hInvSame : ∀ mst' nonB2', Inv {
            mst := mst', nonB2RootKeys := nonB2', bornKeys := sSt.bornKeys,
            targetKey? := none, targetMkSeed? := sSt.targetMkSeed?, targetMkCache := sSt.targetMkCache,
            halted := false, forgedSlot := sSt.forgedSlot || false } :=
          fun _ _ => ⟨fun _ => hI.1 hTkNone, fun h => by cases h⟩
        cases p.matchedSess? with
        | some s =>
          dsimp only; cases p.sameEph
          · simp only [Bool.false_eq_true, ↓reduceIte, hTkNone]
            cases sSt.bornKeys.contains (.inl (s.sid, p.dhRatchet))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hL : sSt.bornKeys.length = cSlot
              · simp only [beq_iff_eq.mpr hL, ↓reduceIte, sampleSlotBirthMkSeed, evalSlotTargetForged, bind_assoc,
                    pure_bind]
                rw [OracleComp.evalDist_bind_bind_swap D sampleBytes32]
                refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ =>
                  OracleComp.evalDist_bind_congr_of_support D _ _ fun ms _ => ?_
                simp only [Option.getD_some]
                cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg <;>
                  (simp only [pure_bind]; exact hT ms _ ⟨fun h => (by cases h), fun _ => by simp; omega⟩ rfl)
              · simp only [beq_false_of_ne hL, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
                rw [OracleComp.evalDist_bind_bind_swap D]
                exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ =>
                  hF _ ⟨fun _ => by have := hI.1 hTkNone; simp; omega, fun h => by cases h⟩ rfl
            · have hNoneNe : ((none : Option (BKey S)) == some (.inl (s.sid, p.dhRatchet))) = false := rfl
              simp only [↓reduceIte, hNoneNe, Bool.false_eq_true, bind_assoc, pure_bind]
              rw [OracleComp.evalDist_bind_bind_swap D]
              exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => hF _ (hInvSame _ _) rfl
          · simp only [↓reduceIte, hTkNone, bind_assoc]
            cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
            | none => simp only [pure_bind]; exact hF _ (hInvSame _ _) rfl
            | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> (simp only [pure_bind]; exact hF _ (hInvSame _ _) rfl)
        | none =>
          dsimp only; simp only [bind_assoc]; rw [OracleComp.evalDist_bind_bind_swap D]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dkp _ => ?_
          rcases dkp with ⟨drKey, roCache'⟩; dsimp only
          cases p.isUncorruptedHonestSender
          · simp only [Bool.false_eq_true, ↓reduceIte, hTkNone, isTargetB2RootKey, bind_assoc]
            rw [OracleComp.evalDist_bind_bind_swap D]
            refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp _ => ?_
            cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none => simp only [pure_bind]; exact hF _ (hInvSame _ _) rfl
            | some sp => rcases sp with ⟨_, _⟩; dsimp only; cases P.aeadDec _ _ _ <;> (simp only [pure_bind]; exact hF _ (hInvSame _ _) rfl)
          · simp only [↓reduceIte, hTkNone]
            cases sSt.nonB2RootKeys.contains drKey.rootKey
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases sSt.bornKeys.contains (.inr (drKey.rootKey, p.dhRatchet))
              · simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hL : sSt.bornKeys.length = cSlot
                · simp only [beq_iff_eq.mpr hL, ↓reduceIte, sampleSlotBirthMkSeed, evalSlotTargetForged, bind_assoc,
                      pure_bind]
                  rw [OracleComp.evalDist_bind_bind_swap D sampleBytes32]
                  refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ =>
                    OracleComp.evalDist_bind_congr_of_support D _ _ fun ms _ => ?_
                  simp only [Option.getD_some]
                  cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg <;>
                    (simp only [pure_bind]; exact hT ms _ ⟨fun h => (by cases h), fun _ => by simp; omega⟩ rfl)
                · simp only [beq_false_of_ne hL, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
                  rw [OracleComp.evalDist_bind_bind_swap D]
                  exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ =>
                    hF _ ⟨fun _ => by have := hI.1 hTkNone; simp; omega, fun h => by cases h⟩ rfl
              · have hNoneNe : ((none : Option (BKey S)) == some (.inr (drKey.rootKey, p.dhRatchet))) = false := rfl
                simp only [↓reduceIte, hNoneNe, Bool.false_eq_true, bind_assoc, pure_bind]
                rw [OracleComp.evalDist_bind_bind_swap D]
                exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => hF _ (hInvSame _ _) rfl
            · simp only [↓reduceIte, bind_assoc, pure_bind]; rw [OracleComp.evalDist_bind_bind_swap D]
              exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => hF _ (hInvSame _ _) rfl
      by_cases hH : sSt.halted
      · exact hNoChange (pure (.noneResp, sSt)) (fun _ => by simp [authM5SlotHaltStep, hH])
          (by simp [authM5SlotHaltStep, hH])
          (fun x hx => by simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩)
      · cases gq with
        | recvOPK k j o msg =>
          unfold authM5SlotHaltStep; simp only [Bool.eq_false_iff.mpr hH, Bool.false_eq_true, ↓reduceIte]
          cases prepareAuthM5RecvOPKPure false P k j o msg sSt.mst with
          | none => simp only [pure_bind]; exact hF _ hI hU
          | some p => exact hRecvUnused p
        | recvNoOPK k j l msg =>
          unfold authM5SlotHaltStep; simp only [Bool.eq_false_iff.mpr hH, Bool.false_eq_true, ↓reduceIte]
          cases prepareAuthM5RecvNoOPKPure false P k j l msg sSt.mst with
          | none => simp only [pure_bind]; exact hF _ hI hU
          | some p => exact hRecvUnused p
        | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
          exact hNoChange (authM5SlotHaltStep (.sampleMkSeed D) S P cSlot _ sSt)
            (fun _ => by unfold authM5SlotHaltStep; simp [Bool.eq_false_iff.mpr hH]) rfl
            (fun x hx => by
              unfold authM5SlotHaltStep at hx
              simp only [Bool.eq_false_iff.mpr hH, Bool.false_eq_true, ↓reduceIte] at hx
              split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
              simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, _, hx⟩
              cases p? with
              | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
              | some p =>
                dsimp only at hx; split at hx
                · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
                · rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
                  simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩)
        | roRootQuery rk dh =>
          exact hNoChange (authM5SlotHaltStep (.sampleMkSeed D) S P cSlot (.roRootQuery rk dh) sSt)
            (fun _ => by unfold authM5SlotHaltStep; simp [Bool.eq_false_iff.mpr hH]) rfl
            (fun x hx => by
              have hNotKill : isTargetB2RootKey sSt.targetKey? rk = false := by rw [hTkNone]; rfl
              unfold authM5SlotHaltStep at hx
              simp only [Bool.eq_false_iff.mpr hH, hNotKill, Bool.false_eq_true, ↓reduceIte,
                MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
              rcases hx with ⟨_, _, rfl⟩; exact ⟨hI, hU⟩)
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | revealDhSecrets =>
          exact hNoChange (authM5SlotHaltStep (.sampleMkSeed D) S P cSlot _ sSt)
            (fun _ => by unfold authM5SlotHaltStep; simp [Bool.eq_false_iff.mpr hH]) rfl
            (fun x hx => by
              unfold authM5SlotHaltStep at hx
              simp only [Bool.eq_false_iff.mpr hH, Bool.false_eq_true, ↓reduceIte,
                MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
              rcases hx with ⟨_, _, rfl⟩; exact ⟨hI, hU⟩))
    A.run (fun x => pure x.2.forgedSlot)
  exact hMain.2 (AuthM5SlotState.empty S secb)
    ⟨fun _ => Nat.zero_le _, fun h => by simp [AuthM5SlotState.empty] at h⟩ rfl

end Proofs.SignalPqxdh.Security

